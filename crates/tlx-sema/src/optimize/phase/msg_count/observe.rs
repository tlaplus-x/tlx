//! Tag-only observation verification, inductive invariant discharging
//! (`R ⊆ B` / `R ∈ SUBSET Elem`), fairness subscript checking, and
//! count-map expression rewriting for `MessageCountCertificate`.

use std::collections::BTreeSet;

use crate::{builtins::Builtin as B, hir::*};

use super::super::{domain::Domains, expr_alpha_eq, flatten_conjuncts, mentions_var, unwrap_tlc_eval};
use super::{BufShape, ElemShape, FieldKey, MessageCountPlan, PoolSpec};

const MAX_OBS_DEPTH: usize = 96;

/// Context for checking tag-only reads of `buf_var` and optional active
/// element locals (`msg` from `Receive`, or `m` from `{m ∈ R[i] : P(m)}`).
#[derive(Clone)]
pub(super) struct ObsCtx<'a> {
    pub(super) buf_var: VarId,
    pub(super) is_indexed: bool,
    pub(super) elem: &'a ElemShape,
    /// Optional active `(idx_expr, msg_local)` from an `InsertFresh`/`InsertAny`
    /// branch so `R[i] \cup {msg}` (e.g. inlined `LET newRcvd == R[i] \cup {msg}`)
    /// is recognized as `R'[i]`.
    pub(super) active_insert: Option<(&'a Option<Expr>, LocalId)>,
    /// Locals whose ONLY allowed reads are field/tuple projections in `elem`.
    pub(super) msg_locals: BTreeSet<LocalId>,
}

impl<'a> ObsCtx<'a> {
    pub(super) fn new(buf_var: VarId, is_indexed: bool, elem: &'a ElemShape) -> Self {
        Self { buf_var, is_indexed, elem, active_insert: None, msg_locals: BTreeSet::new() }
    }

    pub(super) fn with_msg_local(&self, local: LocalId) -> Self {
        let mut next = self.clone();
        next.msg_locals.insert(local);
        next
    }

    pub(super) fn without_locals(&self, shadowed: &[LocalId]) -> Self {
        if shadowed.iter().all(|l| !self.msg_locals.contains(l)) {
            return self.clone();
        }
        let mut next = self.clone();
        for l in shadowed {
            next.msg_locals.remove(l);
        }
        next
    }
}

/// Extract a direct field/tuple projection `local.f` or `local[k]` matching a
/// valid field of `elem`.
pub(super) fn extract_local_field_proj(e: &Expr, elem: &ElemShape) -> Option<(LocalId, FieldKey)> {
    let e = unwrap_tlc_eval(e);
    match &*e.kind {
        ExprKind::Field { record, field } if !elem.is_tuple => {
            let ExprKind::Local(lid) = &*unwrap_tlc_eval(record).kind else { return None };
            let fk = FieldKey::Record(field.clone());
            elem.fields.contains_key(&fk).then_some((*lid, fk))
        }
        ExprKind::FnApp { func, args } if elem.is_tuple && args.len() == 1 => {
            let ExprKind::Local(lid) = &*unwrap_tlc_eval(func).kind else { return None };
            let ExprKind::Num(n) = &*unwrap_tlc_eval(&args[0]).kind else { return None };
            let pos = usize::try_from(*n).ok()?;
            let fk = FieldKey::TupleIdx(pos);
            elem.fields.contains_key(&fk).then_some((*lid, fk))
        }
        _ => None,
    }
}

/// Recognized buffer reference (`R`, `R'`, `R[idx]`, `R'[idx]`, or `R[i] \cup {msg}`).
pub(super) struct BufRef<'a> {
    pub(super) primed: bool,
    pub(super) idx_expr: Option<&'a Expr>,
}

/// Check whether `e` is a direct buffer reference (`R`, `R'`, `R[idx]`, `R'[idx]`,
/// or `buf \cup {msg}` for the active insert local).
pub(super) fn match_buf_ref<'a>(e: &'a Expr, ctx: &ObsCtx<'_>) -> Option<BufRef<'a>> {
    let e = unwrap_tlc_eval(e);
    // Check `buf \cup {msg}` or `{msg} \cup buf` matching the active insert.
    if let (Some((active_idx, msg_lid)), ExprKind::Builtin { op: B::Cup, args }) = (ctx.active_insert, &*e.kind) {
        if args.len() == 2 {
            let is_msg_singleton = |x: &Expr| -> bool {
                matches!(
                    &*unwrap_tlc_eval(x).kind,
                    ExprKind::SetEnum(es) if es.len() == 1 && matches!(&*unwrap_tlc_eval(&es[0]).kind, ExprKind::Local(l) if *l == msg_lid)
                )
            };
            let base_opt = if is_msg_singleton(&args[1]) {
                Some(&args[0])
            } else if is_msg_singleton(&args[0]) {
                Some(&args[1])
            } else {
                None
            };
            if let Some(base) = base_opt {
                if let Some(bref) = match_plain_buf_ref(base, ctx.buf_var, ctx.is_indexed) {
                    if !bref.primed {
                        let idx_ok = match (active_idx, bref.idx_expr) {
                            (None, None) => true,
                            (Some(a), Some(b)) => expr_alpha_eq(a, b),
                            _ => false,
                        };
                        if idx_ok {
                            return Some(BufRef { primed: true, idx_expr: bref.idx_expr });
                        }
                    }
                }
            }
        }
    }
    match_plain_buf_ref(e, ctx.buf_var, ctx.is_indexed)
}

pub(super) fn match_plain_buf_ref(e: &Expr, buf_var: VarId, is_indexed: bool) -> Option<BufRef<'_>> {
    let e = unwrap_tlc_eval(e);
    if !is_indexed {
        return match &*e.kind {
            ExprKind::Var(v) if *v == buf_var => Some(BufRef { primed: false, idx_expr: None }),
            ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => match &*unwrap_tlc_eval(&args[0]).kind {
                ExprKind::Var(v) if *v == buf_var => Some(BufRef { primed: true, idx_expr: None }),
                _ => None,
            },
            _ => None,
        };
    }
    let ExprKind::FnApp { func, args } = &*e.kind else { return None };
    if args.len() != 1 {
        return None;
    }
    match &*unwrap_tlc_eval(func).kind {
        ExprKind::Var(v) if *v == buf_var => Some(BufRef { primed: false, idx_expr: Some(&args[0]) }),
        ExprKind::Builtin { op: B::Prime, args: pargs } if pargs.len() == 1 => match &*unwrap_tlc_eval(&pargs[0]).kind {
            ExprKind::Var(v) if *v == buf_var => Some(BufRef { primed: true, idx_expr: Some(&args[0]) }),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn is_empty_set_expr(e: &Expr) -> bool {
    matches!(&*unwrap_tlc_eval(e).kind, ExprKind::SetEnum(es) if es.is_empty())
}

fn is_buf_or_filtered_buf<'a>(e: &'a Expr, ctx: &ObsCtx<'_>) -> Option<(BufRef<'a>, Option<(LocalId, &'a Expr)>)> {
    let e = unwrap_tlc_eval(e);
    if let Some(bref) = match_buf_ref(e, ctx) {
        return Some((bref, None));
    }
    if let ExprKind::SetFilter { bound, pred } = &*e.kind {
        if let BoundVars::Many(ids) = &bound.vars {
            if let [lid] = ids.as_slice() {
                if let Some(bref) = match_buf_ref(&bound.set, ctx) {
                    return Some((bref, Some((*lid, pred))));
                }
            }
        }
    }
    None
}

fn verify_buf_empty_cmp_read(lhs: &Expr, rhs: &Expr, ctx: &ObsCtx<'_>, observed: &mut BTreeSet<FieldKey>, depth: usize) -> Option<bool> {
    if !is_empty_set_expr(rhs) {
        return None;
    }
    let (bref, filter) = is_buf_or_filtered_buf(lhs, ctx)?;
    if let Some(idx) = bref.idx_expr {
        if !verify_tag_only_reads(idx, ctx, observed, depth + 1) {
            return Some(false);
        }
    }
    if let Some((lid, pred)) = filter {
        let inner_ctx = ctx.with_msg_local(lid);
        return Some(verify_tag_only_reads(pred, &inner_ctx, observed, depth + 1));
    }
    Some(true)
}

fn verify_quant_tag_only_reads(bounds: &[Bound], body: &Expr, ctx: &ObsCtx<'_>, observed: &mut BTreeSet<FieldKey>, depth: usize) -> bool {
    let mut inner_ctx = ctx.clone();
    for b in bounds {
        if let Some((bref, filter)) = is_buf_or_filtered_buf(&b.set, &inner_ctx) {
            if let Some(idx) = bref.idx_expr {
                if !verify_tag_only_reads(idx, &inner_ctx, observed, depth + 1) {
                    return false;
                }
            }
            if let Some((flid, pred)) = filter {
                let fctx = inner_ctx.with_msg_local(flid);
                if !verify_tag_only_reads(pred, &fctx, observed, depth + 1) {
                    return false;
                }
            }
            let BoundVars::Many(ids) = &b.vars else { return false };
            for &id in ids {
                inner_ctx.msg_locals.insert(id);
            }
        } else {
            if !verify_tag_only_reads(&b.set, &inner_ctx, observed, depth + 1) {
                return false;
            }
            inner_ctx = inner_ctx.without_locals(b.vars.locals());
        }
    }
    verify_tag_only_reads(body, &inner_ctx, observed, depth + 1)
}

/// Verify that `e` observes `ctx.buf_var` and every local in `ctx.msg_locals`
/// exclusively through tag-only operations (`Cardinality`, `SetFilter` +
/// `Cardinality`, `\E`, `\A`, `= {}`, `/= {}`, `DOMAIN R`, and direct field/tuple
/// projections of message locals). Records every observed field in `observed`.
pub(super) fn verify_tag_only_reads(e: &Expr, ctx: &ObsCtx<'_>, observed: &mut BTreeSet<FieldKey>, depth: usize) -> bool {
    if depth >= MAX_OBS_DEPTH {
        return false;
    }
    let e = unwrap_tlc_eval(e);
    // Direct field/tuple projection on a tracked message local (`m.type`, `m[1]`, ...).
    if let Some((lid, fk)) = extract_local_field_proj(e, ctx.elem) {
        if ctx.msg_locals.contains(&lid) {
            observed.insert(fk);
            return true;
        }
    }
    match &*e.kind {
        ExprKind::Num(_) | ExprKind::BigNum(_) | ExprKind::Decimal(_) | ExprKind::Str(_) | ExprKind::Bool(_) | ExprKind::Const(_) => true,
        ExprKind::CfgLiteral(_) => true,
        ExprKind::Local(lid) => !ctx.msg_locals.contains(lid),
        ExprKind::Var(v) => *v != ctx.buf_var,
        ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => verify_tag_only_reads(&args[0], ctx, observed, depth + 1),
        ExprKind::Builtin { op: B::Unchanged, args } if args.len() == 1 => {
            !mentions_var(&args[0], ctx.buf_var) && verify_tag_only_reads(&args[0], ctx, observed, depth + 1)
        }
        ExprKind::Builtin { op: B::Domain, args } if args.len() == 1 && ctx.is_indexed => {
            let arg = unwrap_tlc_eval(&args[0]);
            if matches!(&*arg.kind, ExprKind::Var(v) if *v == ctx.buf_var)
                || matches!(&*arg.kind, ExprKind::Builtin { op: B::Prime, args: pargs } if pargs.len() == 1 && matches!(&*unwrap_tlc_eval(&pargs[0]).kind, ExprKind::Var(v) if *v == ctx.buf_var))
            {
                return true;
            }
            verify_tag_only_reads(&args[0], ctx, observed, depth + 1)
        }
        ExprKind::Builtin { op: B::Cardinality, args } if args.len() == 1 => {
            if let Some((bref, filter)) = is_buf_or_filtered_buf(&args[0], ctx) {
                if let Some(idx) = bref.idx_expr {
                    if !verify_tag_only_reads(idx, ctx, observed, depth + 1) {
                        return false;
                    }
                }
                if let Some((lid, pred)) = filter {
                    let inner_ctx = ctx.with_msg_local(lid);
                    return verify_tag_only_reads(pred, &inner_ctx, observed, depth + 1);
                }
                return true;
            }
            verify_tag_only_reads(&args[0], ctx, observed, depth + 1)
        }
        ExprKind::Builtin { op: B::Eq | B::Neq, args } if args.len() == 2 => {
            if let Some(res) = verify_buf_empty_cmp_read(&args[0], &args[1], ctx, observed, depth) {
                return res;
            }
            if let Some(res) = verify_buf_empty_cmp_read(&args[1], &args[0], ctx, observed, depth) {
                return res;
            }
            verify_tag_only_reads(&args[0], ctx, observed, depth + 1) && verify_tag_only_reads(&args[1], ctx, observed, depth + 1)
        }
        ExprKind::Quant { kind: QuantKind::Exists | QuantKind::Forall, bounds, body } => {
            verify_quant_tag_only_reads(bounds, body, ctx, observed, depth)
        }
        ExprKind::And(es) | ExprKind::Or(es) | ExprKind::Tuple(es) | ExprKind::SetEnum(es) => {
            es.iter().all(|x| verify_tag_only_reads(x, ctx, observed, depth + 1))
        }
        ExprKind::If { cond, then, els } => {
            verify_tag_only_reads(cond, ctx, observed, depth + 1)
                && verify_tag_only_reads(then, ctx, observed, depth + 1)
                && verify_tag_only_reads(els, ctx, observed, depth + 1)
        }
        ExprKind::Case { arms, other } => {
            arms.iter()
                .all(|(c, v)| verify_tag_only_reads(c, ctx, observed, depth + 1) && verify_tag_only_reads(v, ctx, observed, depth + 1))
                && other.as_ref().is_none_or(|o| verify_tag_only_reads(o, ctx, observed, depth + 1))
        }
        ExprKind::Builtin { args, .. } => args.iter().all(|a| verify_tag_only_reads(a, ctx, observed, depth + 1)),
        ExprKind::FnApp { func, args } => {
            verify_tag_only_reads(func, ctx, observed, depth + 1) && args.iter().all(|a| verify_tag_only_reads(a, ctx, observed, depth + 1))
        }
        ExprKind::Field { record, .. } => verify_tag_only_reads(record, ctx, observed, depth + 1),
        ExprKind::Record(fs) | ExprKind::RecordSet(fs) => fs.iter().all(|(_, v)| verify_tag_only_reads(v, ctx, observed, depth + 1)),
        ExprKind::FnSet { domain, range } => {
            verify_tag_only_reads(domain, ctx, observed, depth + 1) && verify_tag_only_reads(range, ctx, observed, depth + 1)
        }
        ExprKind::SetFilter { bound, pred } => {
            if !verify_tag_only_reads(&bound.set, ctx, observed, depth + 1) {
                return false;
            }
            let inner_ctx = ctx.without_locals(bound.vars.locals());
            verify_tag_only_reads(pred, &inner_ctx, observed, depth + 1)
        }
        ExprKind::SetMap { expr, bounds } | ExprKind::FnConstruct { bounds, body: expr } => {
            let mut inner_ctx = ctx.clone();
            for b in bounds {
                if !verify_tag_only_reads(&b.set, &inner_ctx, observed, depth + 1) {
                    return false;
                }
                inner_ctx = inner_ctx.without_locals(b.vars.locals());
            }
            verify_tag_only_reads(expr, &inner_ctx, observed, depth + 1)
        }
        ExprKind::Except { base, updates } => {
            if !verify_tag_only_reads(base, ctx, observed, depth + 1) {
                return false;
            }
            for (path, rhs) in updates {
                for step in path {
                    if let ExceptKey::Index(ks) = step {
                        if !ks.iter().all(|k| verify_tag_only_reads(k, ctx, observed, depth + 1)) {
                            return false;
                        }
                    }
                }
                if !verify_tag_only_reads(rhs, ctx, observed, depth + 1) {
                    return false;
                }
            }
            true
        }
        ExprKind::AngleAction { action, sub } | ExprKind::BoxAction { action, sub } => {
            verify_tag_only_reads(action, ctx, observed, depth + 1) && verify_tag_only_reads(sub, ctx, observed, depth + 1)
        }
        _ => false,
    }
}

/// Check if `set_expr` is a superset of `elem` (`[f1 : D1', ...]` or `D1' \X ...`).
fn elem_contained_in_set_expr(set_expr: &Expr, elem: &ElemShape, domains: &Domains) -> bool {
    let set_expr = unwrap_tlc_eval(set_expr);
    if !elem.is_tuple {
        let ExprKind::RecordSet(fs) = &*set_expr.kind else { return false };
        if fs.len() != elem.fields.len() {
            return false;
        }
        for (name, dom_e) in fs {
            let fk = FieldKey::Record(name.clone());
            let Some(req_atoms) = elem.fields.get(&fk) else { return false };
            let Some(avail_atoms) = domains.exact_set(dom_e) else { return false };
            if !req_atoms.is_subset(&avail_atoms) {
                return false;
            }
        }
        return true;
    }
    // Tuple `D1 \X D2 \X ...`: preserve direct HIR product arguments (do NOT
    // flatten nested `(A \X B) \X C`) and require atomic slot domains matching
    // `elem.fields`.
    let ExprKind::Builtin { op: B::Times, args } = &*set_expr.kind else { return false };
    if args.len() != elem.fields.len() {
        return false;
    }
    for (i, part) in args.iter().enumerate() {
        let fk = FieldKey::TupleIdx(i + 1);
        let Some(req_atoms) = elem.fields.get(&fk) else { return false };
        let Some(avail_atoms) = domains.exact_set(part) else { return false };
        if !req_atoms.is_subset(&avail_atoms) {
            return false;
        }
    }
    true
}

fn idx_domain_matches(dom_e: &Expr, buf_var: VarId, buf_shape: &BufShape, domains: &Domains) -> bool {
    let dom_e = unwrap_tlc_eval(dom_e);
    if let ExprKind::Builtin { op: B::Domain, args } = &*dom_e.kind {
        if args.len() == 1 && matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Var(v) if *v == buf_var) {
            return true;
        }
    }
    let BufShape::Indexed { idx_atoms, .. } = buf_shape else { return false };
    domains.exact_set(dom_e).is_some_and(|s| &s == idx_atoms)
}

/// Check whether a single conjunct `c` is inductively implied by `valid s := ∀ i, R[i] ⊆ B`
/// together with `B ⊆ Elem` and `DOMAIN R = Idx`.
fn is_discharged_conjunct(
    c: &Expr,
    buf_var: VarId,
    buf_shape: &BufShape,
    pool: &PoolSpec,
    elem: &ElemShape,
    domains: &Domains,
    bound_idx_local: Option<LocalId>,
) -> bool {
    let c = unwrap_tlc_eval(c);
    // Peel `\A i \in Idx : ...` (or `\A i \in DOMAIN R : ...`).
    if let ExprKind::Quant { kind: QuantKind::Forall, bounds, body } = &*c.kind {
        if bound_idx_local.is_none() && bounds.len() == 1 {
            if let BoundVars::Many(ids) = &bounds[0].vars {
                if let [lid] = ids.as_slice() {
                    if idx_domain_matches(&bounds[0].set, buf_var, buf_shape, domains) {
                        let mut sub_conj = Vec::new();
                        flatten_conjuncts(body, &mut sub_conj);
                        return !sub_conj.is_empty()
                            && sub_conj.iter().all(|sc| is_discharged_conjunct(sc, buf_var, buf_shape, pool, elem, domains, Some(*lid)));
                    }
                }
            }
        }
        return false;
    }

    let is_target_buf = |lhs: &Expr| -> bool {
        let lhs = unwrap_tlc_eval(lhs);
        match (buf_shape, bound_idx_local) {
            (BufShape::Scalar, None) => matches!(&*lhs.kind, ExprKind::Var(v) if *v == buf_var),
            (BufShape::Indexed { .. }, Some(lid)) => matches!(
                &*lhs.kind,
                ExprKind::FnApp { func, args }
                    if args.len() == 1
                        && matches!(&*unwrap_tlc_eval(func).kind, ExprKind::Var(v) if *v == buf_var)
                        && matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Local(l) if *l == lid)
            ),
            _ => false,
        }
    };

    let is_valid_superset = |sup: &Expr| -> bool { pool.matches_expr(sup) || elem_contained_in_set_expr(sup, elem, domains) };

    match &*c.kind {
        // `R[i] \subseteq B` or `R[i] \subseteq Elem` (or scalar `R \subseteq ...`).
        ExprKind::Builtin { op: B::SubsetEq, args } if args.len() == 2 => is_target_buf(&args[0]) && is_valid_superset(&args[1]),
        // `R[i] \in SUBSET B` or `R[i] \in SUBSET Elem` or `R \in [Idx -> SUBSET (B | Elem)]`.
        ExprKind::Builtin { op: B::In, args } if args.len() == 2 => {
            let rhs = unwrap_tlc_eval(&args[1]);
            if is_target_buf(&args[0]) {
                if let ExprKind::Builtin { op: B::Subset, args: sargs } = &*rhs.kind {
                    if sargs.len() == 1 && is_valid_superset(&sargs[0]) {
                        return true;
                    }
                }
            }
            if bound_idx_local.is_none()
                && matches!(buf_shape, BufShape::Indexed { .. })
                && matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Var(v) if *v == buf_var)
            {
                if let ExprKind::FnSet { domain, range } = &*rhs.kind {
                    if idx_domain_matches(domain, buf_var, buf_shape, domains) {
                        if let ExprKind::Builtin { op: B::Subset, args: sargs } = &*unwrap_tlc_eval(range).kind {
                            if sargs.len() == 1 && is_valid_superset(&sargs[0]) {
                                return true;
                            }
                        }
                    }
                }
            }
            false
        }
        // `DOMAIN R = Idx` or `Idx = DOMAIN R`.
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 && bound_idx_local.is_none() => {
            let is_dom_r = |e: &Expr| -> bool {
                matches!(
                    &*unwrap_tlc_eval(e).kind,
                    ExprKind::Builtin { op: B::Domain, args: dargs }
                        if dargs.len() == 1 && matches!(&*unwrap_tlc_eval(&dargs[0]).kind, ExprKind::Var(v) if *v == buf_var)
                )
            };
            (is_dom_r(&args[0]) && idx_domain_matches(&args[1], buf_var, buf_shape, domains))
                || (is_dom_r(&args[1]) && idx_domain_matches(&args[0], buf_var, buf_shape, domains))
        }
        _ => false,
    }
}

/// Partition state predicates (`INVARIANT` / `init_props` / `CONSTRAINT`) into
/// inductively discharged conjuncts (`R ⊆ B`, `R ∈ [Idx -> SUBSET Elem]`, etc.)
/// and residual predicates that must still pass tag-only observation checking.
pub(super) fn discharge_state_preds(
    preds: &[Expr],
    buf_var: VarId,
    buf_shape: &BufShape,
    pool: &PoolSpec,
    elem: &ElemShape,
    domains: &Domains,
) -> (bool, Vec<Expr>) {
    let mut discharged_any = false;
    let mut residual = Vec::new();
    for pred in preds {
        let mut conjs = Vec::new();
        flatten_conjuncts(pred, &mut conjs);
        for c in conjs {
            if is_discharged_conjunct(c, buf_var, buf_shape, pool, elem, domains, None) {
                discharged_any = true;
            } else {
                residual.push(c.clone());
            }
        }
    }
    (discharged_any, residual)
}

/// Whether `op` is a pure, non-modal, state-independent builtin (excluding
/// `Prime`, `Unchanged`, `Enabled`, temporal operators, `TLCGet`/`RandomElement`,
/// IO, etc.).
pub(super) fn is_pure_non_modal_builtin(op: B) -> bool {
    !op.is_volatile() && (op.is_strict_value_op() || matches!(op, B::Not | B::Implies | B::TLCEval))
}

/// Recursive decomposition of a fairness/action subscript `sub` (from `<<Act>>_sub`):
/// separates bare `Var(buf_var)` leaves (which correspond to `R' /= R ↔ K' /= K`)
/// from retained state-level expressions (buffer-free or tag-only computed
/// expressions over `R`, which lower to `leaf' /= leaf` over count maps).
#[derive(Clone, Debug, Default)]
pub(super) struct DecomposedSubscript {
    pub(super) has_bare_buf: bool,
    pub(super) retained_leaves: Vec<Expr>,
}

/// Recursively decompose `sub` into bare `buf_var` leaves and retained
/// state-level expressions, failing closed (`None`) on any leaf that reads
/// hidden fields, bare `buf_var` inside a compound expression, or non-state-level
/// operators.
pub(super) fn decompose_fair_subscript(sub: &Expr, ctx: &ObsCtx<'_>, observed: &mut BTreeSet<FieldKey>) -> Option<DecomposedSubscript> {
    let mut out = DecomposedSubscript::default();
    decompose_fair_subscript_rec(sub, ctx, observed, &mut out, 0)?;
    Some(out)
}

fn decompose_fair_subscript_rec(
    sub: &Expr,
    ctx: &ObsCtx<'_>,
    observed: &mut BTreeSet<FieldKey>,
    out: &mut DecomposedSubscript,
    depth: usize,
) -> Option<()> {
    if depth >= MAX_OBS_DEPTH {
        return None;
    }
    let sub = unwrap_tlc_eval(sub);
    match &*sub.kind {
        ExprKind::Var(v) if *v == ctx.buf_var => {
            out.has_bare_buf = true;
            Some(())
        }
        ExprKind::Tuple(es) => {
            for item in es {
                decompose_fair_subscript_rec(item, ctx, observed, out, depth + 1)?;
            }
            Some(())
        }
        _ => {
            // Every non-bare leaf must be pure state-level (primable cleanly)
            // and read `buf_var` exclusively through tag-only operations.
            if !verify_tag_only_reads(sub, ctx, observed, 0) {
                return None;
            }
            push_prime_to_vars(sub)?;
            out.retained_leaves.push(sub.clone());
            Some(())
        }
    }
}

/// Push `Prime` (`'`) down to every `ExprKind::Var` leaf of a pure state-level
/// expression, failing closed (`None`) on any modal, action, volatile, or
/// unexpanded node (`Prime`, `Unchanged`, `Enabled`, `Apply`, `InstVar`, etc.).
pub(super) fn push_prime_to_vars(e: &Expr) -> Option<Expr> {
    push_prime_to_vars_rec(e, 0)
}

fn push_prime_to_vars_rec(e: &Expr, depth: usize) -> Option<Expr> {
    if depth >= MAX_OBS_DEPTH {
        return None;
    }
    let span = e.span;
    let e = unwrap_tlc_eval(e);
    match &*e.kind {
        ExprKind::Num(_)
        | ExprKind::BigNum(_)
        | ExprKind::Decimal(_)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::Const(_)
        | ExprKind::CfgLiteral(_)
        | ExprKind::Local(_) => Some(e.clone()),
        ExprKind::Var(_) => Some(Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![e.clone()] }, span)),
        ExprKind::And(es) => {
            Some(Expr::new(ExprKind::And(es.iter().map(|x| push_prime_to_vars_rec(x, depth + 1)).collect::<Option<_>>()?), span))
        }
        ExprKind::Or(es) => {
            Some(Expr::new(ExprKind::Or(es.iter().map(|x| push_prime_to_vars_rec(x, depth + 1)).collect::<Option<_>>()?), span))
        }
        ExprKind::Tuple(es) => {
            Some(Expr::new(ExprKind::Tuple(es.iter().map(|x| push_prime_to_vars_rec(x, depth + 1)).collect::<Option<_>>()?), span))
        }
        ExprKind::SetEnum(es) => {
            Some(Expr::new(ExprKind::SetEnum(es.iter().map(|x| push_prime_to_vars_rec(x, depth + 1)).collect::<Option<_>>()?), span))
        }
        ExprKind::Builtin { op, args } if is_pure_non_modal_builtin(*op) => Some(Expr::new(
            ExprKind::Builtin { op: *op, args: args.iter().map(|a| push_prime_to_vars_rec(a, depth + 1)).collect::<Option<_>>()? },
            span,
        )),
        ExprKind::FnApp { func, args } => Some(Expr::new(
            ExprKind::FnApp {
                func: push_prime_to_vars_rec(func, depth + 1)?,
                args: args.iter().map(|a| push_prime_to_vars_rec(a, depth + 1)).collect::<Option<_>>()?,
            },
            span,
        )),
        ExprKind::Field { record, field } => {
            Some(Expr::new(ExprKind::Field { record: push_prime_to_vars_rec(record, depth + 1)?, field: field.clone() }, span))
        }
        ExprKind::Record(fs) => Some(Expr::new(
            ExprKind::Record(fs.iter().map(|(k, v)| Some((k.clone(), push_prime_to_vars_rec(v, depth + 1)?))).collect::<Option<_>>()?),
            span,
        )),
        ExprKind::RecordSet(fs) => Some(Expr::new(
            ExprKind::RecordSet(fs.iter().map(|(k, v)| Some((k.clone(), push_prime_to_vars_rec(v, depth + 1)?))).collect::<Option<_>>()?),
            span,
        )),
        ExprKind::FnSet { domain, range } => Some(Expr::new(
            ExprKind::FnSet { domain: push_prime_to_vars_rec(domain, depth + 1)?, range: push_prime_to_vars_rec(range, depth + 1)? },
            span,
        )),
        ExprKind::If { cond, then, els } => Some(Expr::new(
            ExprKind::If {
                cond: push_prime_to_vars_rec(cond, depth + 1)?,
                then: push_prime_to_vars_rec(then, depth + 1)?,
                els: push_prime_to_vars_rec(els, depth + 1)?,
            },
            span,
        )),
        ExprKind::Case { arms, other } => {
            let new_arms = arms
                .iter()
                .map(|(c, v)| Some((push_prime_to_vars_rec(c, depth + 1)?, push_prime_to_vars_rec(v, depth + 1)?)))
                .collect::<Option<Vec<_>>>()?;
            let new_other = match other.as_ref() {
                Some(o) => Some(push_prime_to_vars_rec(o, depth + 1)?),
                None => None,
            };
            Some(Expr::new(ExprKind::Case { arms: new_arms, other: new_other }, span))
        }
        ExprKind::Quant { kind, bounds, body } => {
            let new_bounds = bounds
                .iter()
                .map(|b| Some(Bound { vars: b.vars.clone(), set: push_prime_to_vars_rec(&b.set, depth + 1)? }))
                .collect::<Option<Vec<_>>>()?;
            Some(Expr::new(ExprKind::Quant { kind: *kind, bounds: new_bounds, body: push_prime_to_vars_rec(body, depth + 1)? }, span))
        }
        ExprKind::SetFilter { bound, pred } => Some(Expr::new(
            ExprKind::SetFilter {
                bound: Bound { vars: bound.vars.clone(), set: push_prime_to_vars_rec(&bound.set, depth + 1)? },
                pred: push_prime_to_vars_rec(pred, depth + 1)?,
            },
            span,
        )),
        ExprKind::SetMap { expr, bounds } => {
            let new_bounds = bounds
                .iter()
                .map(|b| Some(Bound { vars: b.vars.clone(), set: push_prime_to_vars_rec(&b.set, depth + 1)? }))
                .collect::<Option<Vec<_>>>()?;
            Some(Expr::new(ExprKind::SetMap { expr: push_prime_to_vars_rec(expr, depth + 1)?, bounds: new_bounds }, span))
        }
        ExprKind::FnConstruct { bounds, body } => {
            let new_bounds = bounds
                .iter()
                .map(|b| Some(Bound { vars: b.vars.clone(), set: push_prime_to_vars_rec(&b.set, depth + 1)? }))
                .collect::<Option<Vec<_>>>()?;
            Some(Expr::new(ExprKind::FnConstruct { bounds: new_bounds, body: push_prime_to_vars_rec(body, depth + 1)? }, span))
        }
        ExprKind::Except { base, updates } => {
            let new_base = push_prime_to_vars_rec(base, depth + 1)?;
            let mut new_updates = Vec::with_capacity(updates.len());
            for (path, rhs) in updates {
                let mut new_path = Vec::with_capacity(path.len());
                for step in path {
                    match step {
                        ExceptKey::Field(f) => new_path.push(ExceptKey::Field(f.clone())),
                        ExceptKey::Index(ks) => {
                            new_path.push(ExceptKey::Index(ks.iter().map(|k| push_prime_to_vars_rec(k, depth + 1)).collect::<Option<_>>()?))
                        }
                    }
                }
                new_updates.push((new_path, push_prime_to_vars_rec(rhs, depth + 1)?));
            }
            Some(Expr::new(ExprKind::Except { base: new_base, updates: new_updates }, span))
        }
        _ => None,
    }
}

/// Build an expression looking up the count `K[idx][t0][t1]...` (or `K[t0][t1]...`
/// for scalar `R`) from the count-map variable `plan.buf_var` (unprimed or primed).
pub(super) fn count_lookup_expr(plan: &MessageCountPlan, primed: bool, idx_expr: Option<Expr>, tag_args: &[Expr], span: Span) -> Expr {
    let base_var = Expr::new(ExprKind::Var(plan.buf_var), span);
    let mut cur = if primed { Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![base_var] }, span) } else { base_var };
    if let Some(idx) = idx_expr {
        cur = Expr::new(ExprKind::FnApp { func: cur, args: vec![idx] }, span);
    }
    for targ in tag_args {
        cur = Expr::new(ExprKind::FnApp { func: cur, args: vec![targ.clone()] }, span);
    }
    cur
}

fn rewrite_vec_to_count(
    es: &[Expr],
    plan: &MessageCountPlan,
    active_insert: Option<(&Option<Expr>, LocalId)>,
    msg_tag_map: &[(LocalId, Vec<(FieldKey, LocalId)>)],
    next_local: &mut u32,
) -> Option<Vec<Expr>> {
    es.iter().map(|x| rewrite_to_count_expr(x, plan, active_insert, msg_tag_map, next_local)).collect()
}

fn rewrite_bounds_and_body(
    bounds: &[Bound],
    body: &Expr,
    plan: &MessageCountPlan,
    active_insert: Option<(&Option<Expr>, LocalId)>,
    msg_tag_map: &[(LocalId, Vec<(FieldKey, LocalId)>)],
    next_local: &mut u32,
) -> Option<(Vec<Bound>, Expr)> {
    let mut sub_map = msg_tag_map.to_vec();
    let mut new_bounds = Vec::with_capacity(bounds.len());
    for b in bounds {
        let ns = rewrite_to_count_expr(&b.set, plan, active_insert, &sub_map, next_local)?;
        sub_map.retain(|(l, _)| !b.vars.locals().contains(l));
        new_bounds.push(Bound { vars: b.vars.clone(), set: ns });
    }
    let new_body = rewrite_to_count_expr(body, plan, active_insert, &sub_map, next_local)?;
    Some((new_bounds, new_body))
}

#[allow(clippy::too_many_arguments)]
fn rewrite_builtin_to_count(
    e: &Expr,
    op: B,
    args: &[Expr],
    plan: &MessageCountPlan,
    ctx: &ObsCtx<'_>,
    active_insert: Option<(&Option<Expr>, LocalId)>,
    msg_tag_map: &[(LocalId, Vec<(FieldKey, LocalId)>)],
    next_local: &mut u32,
    span: Span,
) -> Option<Expr> {
    match (op, args) {
        (B::Domain, [arg0]) if ctx.is_indexed => {
            let arg = unwrap_tlc_eval(arg0);
            if matches!(&*arg.kind, ExprKind::Var(v) if *v == plan.buf_var)
                || matches!(&*arg.kind, ExprKind::Builtin { op: B::Prime, args: pargs } if pargs.len() == 1 && matches!(&*unwrap_tlc_eval(&pargs[0]).kind, ExprKind::Var(v) if *v == plan.buf_var))
            {
                return Some(e.clone());
            }
            Some(Expr::new(
                ExprKind::Builtin { op: B::Domain, args: vec![rewrite_to_count_expr(arg0, plan, active_insert, msg_tag_map, next_local)?] },
                span,
            ))
        }
        (B::Cardinality, [arg0]) => {
            if let Some((bref, filter)) = is_buf_or_filtered_buf(arg0, ctx) {
                let idx = match bref.idx_expr {
                    Some(ix) => Some(rewrite_to_count_expr(ix, plan, active_insert, msg_tag_map, next_local)?),
                    None => None,
                };
                return rewrite_buf_cardinality(plan, bref.primed, idx, filter, active_insert, msg_tag_map, next_local, span);
            }
            Some(Expr::new(
                ExprKind::Builtin {
                    op: B::Cardinality,
                    args: vec![rewrite_to_count_expr(arg0, plan, active_insert, msg_tag_map, next_local)?],
                },
                span,
            ))
        }
        (B::Eq | B::Neq, [a0, a1]) => {
            let try_empty = |lhs: &Expr, rhs: &Expr, next_local: &mut u32| -> Option<Option<Expr>> {
                if !is_empty_set_expr(rhs) {
                    return None;
                }
                let (bref, filter) = is_buf_or_filtered_buf(lhs, ctx)?;
                let idx = match bref.idx_expr {
                    Some(ix) => Some(rewrite_to_count_expr(ix, plan, active_insert, msg_tag_map, next_local)?),
                    None => None,
                };
                Some(rewrite_buf_empty_cmp(plan, op == B::Eq, bref.primed, idx, filter, active_insert, msg_tag_map, next_local, span))
            };
            if let Some(res) = try_empty(a0, a1, next_local) {
                return res;
            }
            if let Some(res) = try_empty(a1, a0, next_local) {
                return res;
            }
            let r0 = rewrite_to_count_expr(a0, plan, active_insert, msg_tag_map, next_local)?;
            let r1 = rewrite_to_count_expr(a1, plan, active_insert, msg_tag_map, next_local)?;
            Some(Expr::new(ExprKind::Builtin { op, args: vec![r0, r1] }, span))
        }
        _ => {
            Some(Expr::new(ExprKind::Builtin { op, args: rewrite_vec_to_count(args, plan, active_insert, msg_tag_map, next_local)? }, span))
        }
    }
}

/// Rewrite a verified tag-only HIR expression over concrete `R` / `R'` / `msg`
/// into an equivalent HIR expression over the count-map variable `K` (stored at
/// `plan.buf_var`) and tag-field locals, ready for `EquivSym` / `TemporalSym`
/// lowering (`sym.rs`).
pub(super) fn rewrite_to_count_expr(
    e: &Expr,
    plan: &MessageCountPlan,
    active_insert: Option<(&Option<Expr>, LocalId)>,
    msg_tag_map: &[(LocalId, Vec<(FieldKey, LocalId)>)],
    next_local: &mut u32,
) -> Option<Expr> {
    let span = e.span;
    let e = unwrap_tlc_eval(e);
    let ctx = ObsCtx {
        buf_var: plan.buf_var,
        is_indexed: matches!(plan.buf_shape, BufShape::Indexed { .. }),
        elem: &plan.elem,
        active_insert,
        msg_locals: msg_tag_map.iter().map(|(l, _)| *l).collect(),
    };

    // Replace `m.f` / `m[pos]` with the bound tag local `t_f`.
    if let Some((lid, fk)) = extract_local_field_proj(e, &plan.elem) {
        if let Some((_, fields)) = msg_tag_map.iter().find(|(l, _)| *l == lid) {
            let (_, tag_lid) = fields.iter().find(|(k, _)| k == &fk)?;
            return Some(Expr::new(ExprKind::Local(*tag_lid), span));
        }
    }

    match &*e.kind {
        ExprKind::Num(_)
        | ExprKind::BigNum(_)
        | ExprKind::Decimal(_)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::Const(_)
        | ExprKind::CfgLiteral(_) => Some(e.clone()),
        ExprKind::Local(lid) => (!msg_tag_map.iter().any(|(l, _)| l == lid)).then(|| e.clone()),
        ExprKind::Var(v) => (*v != plan.buf_var).then(|| e.clone()),
        ExprKind::Builtin { op, args } => rewrite_builtin_to_count(e, *op, args, plan, &ctx, active_insert, msg_tag_map, next_local, span),
        ExprKind::Quant { kind: qk @ (QuantKind::Exists | QuantKind::Forall), bounds, body } => {
            rewrite_quant_to_counts(*qk, bounds, body, plan, &ctx, active_insert, msg_tag_map, next_local, span)
        }
        ExprKind::And(es) => Some(Expr::new(ExprKind::And(rewrite_vec_to_count(es, plan, active_insert, msg_tag_map, next_local)?), span)),
        ExprKind::Or(es) => Some(Expr::new(ExprKind::Or(rewrite_vec_to_count(es, plan, active_insert, msg_tag_map, next_local)?), span)),
        ExprKind::Tuple(es) => {
            Some(Expr::new(ExprKind::Tuple(rewrite_vec_to_count(es, plan, active_insert, msg_tag_map, next_local)?), span))
        }
        ExprKind::SetEnum(es) => {
            Some(Expr::new(ExprKind::SetEnum(rewrite_vec_to_count(es, plan, active_insert, msg_tag_map, next_local)?), span))
        }
        ExprKind::If { cond, then, els } => Some(Expr::new(
            ExprKind::If {
                cond: rewrite_to_count_expr(cond, plan, active_insert, msg_tag_map, next_local)?,
                then: rewrite_to_count_expr(then, plan, active_insert, msg_tag_map, next_local)?,
                els: rewrite_to_count_expr(els, plan, active_insert, msg_tag_map, next_local)?,
            },
            span,
        )),
        ExprKind::Case { arms, other } => {
            let new_arms = arms
                .iter()
                .map(|(c, v)| {
                    Some((
                        rewrite_to_count_expr(c, plan, active_insert, msg_tag_map, next_local)?,
                        rewrite_to_count_expr(v, plan, active_insert, msg_tag_map, next_local)?,
                    ))
                })
                .collect::<Option<Vec<_>>>()?;
            let new_other = match other.as_ref() {
                Some(o) => Some(rewrite_to_count_expr(o, plan, active_insert, msg_tag_map, next_local)?),
                None => None,
            };
            Some(Expr::new(ExprKind::Case { arms: new_arms, other: new_other }, span))
        }
        ExprKind::FnApp { func, args } => Some(Expr::new(
            ExprKind::FnApp {
                func: rewrite_to_count_expr(func, plan, active_insert, msg_tag_map, next_local)?,
                args: rewrite_vec_to_count(args, plan, active_insert, msg_tag_map, next_local)?,
            },
            span,
        )),
        ExprKind::Field { record, field } => Some(Expr::new(
            ExprKind::Field { record: rewrite_to_count_expr(record, plan, active_insert, msg_tag_map, next_local)?, field: field.clone() },
            span,
        )),
        ExprKind::Record(fs) => Some(Expr::new(
            ExprKind::Record(
                fs.iter()
                    .map(|(k, v)| Some((k.clone(), rewrite_to_count_expr(v, plan, active_insert, msg_tag_map, next_local)?)))
                    .collect::<Option<_>>()?,
            ),
            span,
        )),
        ExprKind::RecordSet(fs) => Some(Expr::new(
            ExprKind::RecordSet(
                fs.iter()
                    .map(|(k, v)| Some((k.clone(), rewrite_to_count_expr(v, plan, active_insert, msg_tag_map, next_local)?)))
                    .collect::<Option<_>>()?,
            ),
            span,
        )),
        ExprKind::FnSet { domain, range } => Some(Expr::new(
            ExprKind::FnSet {
                domain: rewrite_to_count_expr(domain, plan, active_insert, msg_tag_map, next_local)?,
                range: rewrite_to_count_expr(range, plan, active_insert, msg_tag_map, next_local)?,
            },
            span,
        )),
        ExprKind::SetFilter { bound, pred } => {
            let new_set = rewrite_to_count_expr(&bound.set, plan, active_insert, msg_tag_map, next_local)?;
            let sub_map: Vec<_> = msg_tag_map.iter().filter(|(l, _)| !bound.vars.locals().contains(l)).cloned().collect();
            let new_pred = rewrite_to_count_expr(pred, plan, active_insert, &sub_map, next_local)?;
            Some(Expr::new(ExprKind::SetFilter { bound: Bound { vars: bound.vars.clone(), set: new_set }, pred: new_pred }, span))
        }
        ExprKind::SetMap { expr, bounds } => {
            let (new_bounds, new_expr) = rewrite_bounds_and_body(bounds, expr, plan, active_insert, msg_tag_map, next_local)?;
            Some(Expr::new(ExprKind::SetMap { expr: new_expr, bounds: new_bounds }, span))
        }
        ExprKind::FnConstruct { bounds, body } => {
            let (new_bounds, new_body) = rewrite_bounds_and_body(bounds, body, plan, active_insert, msg_tag_map, next_local)?;
            Some(Expr::new(ExprKind::FnConstruct { bounds: new_bounds, body: new_body }, span))
        }
        ExprKind::Except { base, updates } => rewrite_except_to_count(base, updates, plan, active_insert, msg_tag_map, next_local, span),
        ExprKind::AngleAction { action, sub } => Some(Expr::new(
            ExprKind::AngleAction {
                action: rewrite_to_count_expr(action, plan, active_insert, msg_tag_map, next_local)?,
                sub: rewrite_to_count_expr(sub, plan, active_insert, msg_tag_map, next_local)?,
            },
            span,
        )),
        ExprKind::BoxAction { action, sub } => Some(Expr::new(
            ExprKind::BoxAction {
                action: rewrite_to_count_expr(action, plan, active_insert, msg_tag_map, next_local)?,
                sub: rewrite_to_count_expr(sub, plan, active_insert, msg_tag_map, next_local)?,
            },
            span,
        )),
        _ => None,
    }
}

fn rewrite_except_to_count(
    base: &Expr,
    updates: &[(Vec<ExceptKey>, Expr)],
    plan: &MessageCountPlan,
    active_insert: Option<(&Option<Expr>, LocalId)>,
    msg_tag_map: &[(LocalId, Vec<(FieldKey, LocalId)>)],
    next_local: &mut u32,
    span: Span,
) -> Option<Expr> {
    let new_base = rewrite_to_count_expr(base, plan, active_insert, msg_tag_map, next_local)?;
    let mut new_updates = Vec::with_capacity(updates.len());
    for (path, rhs) in updates {
        let mut new_path = Vec::with_capacity(path.len());
        for step in path {
            match step {
                ExceptKey::Field(f) => new_path.push(ExceptKey::Field(f.clone())),
                ExceptKey::Index(ks) => {
                    new_path.push(ExceptKey::Index(rewrite_vec_to_count(ks, plan, active_insert, msg_tag_map, next_local)?))
                }
            }
        }
        let new_rhs = rewrite_to_count_expr(rhs, plan, active_insert, msg_tag_map, next_local)?;
        new_updates.push((new_path, new_rhs));
    }
    Some(Expr::new(ExprKind::Except { base: new_base, updates: new_updates }, span))
}

/// Rewrite `Cardinality({m ∈ buf : P(m)})` or `Cardinality(buf)` into a
/// commutative-associative `MapThenFoldSet` integer sum over matching tag
/// buckets (or direct `K[i]` when `tag_fields.is_empty()`).
#[allow(clippy::too_many_arguments)]
fn rewrite_buf_cardinality(
    plan: &MessageCountPlan,
    primed: bool,
    idx: Option<Expr>,
    filter: Option<(LocalId, &Expr)>,
    active_insert: Option<(&Option<Expr>, LocalId)>,
    msg_tag_map: &[(LocalId, Vec<(FieldKey, LocalId)>)],
    next_local: &mut u32,
    span: Span,
) -> Option<Expr> {
    if plan.tag_fields.is_empty() {
        let k_val = count_lookup_expr(plan, primed, idx, &[], span);
        let Some((mlid, pred)) = filter else { return Some(k_val) };
        let mut sub_map = msg_tag_map.to_vec();
        sub_map.push((mlid, Vec::new()));
        let p = rewrite_to_count_expr(pred, plan, active_insert, &sub_map, next_local)?;
        return Some(Expr::new(ExprKind::If { cond: p, then: k_val, els: Expr::new(ExprKind::Num(0), span) }, span));
    }
    let alloc = |next: &mut u32| -> LocalId {
        let id = LocalId(*next);
        *next += 1;
        id
    };
    let tag_args_for = |lid: LocalId| -> Vec<Expr> {
        if plan.tag_dom_exprs.len() == 1 {
            vec![Expr::new(ExprKind::Local(lid), span)]
        } else {
            (1..=plan.tag_dom_exprs.len())
                .map(|pos| {
                    Expr::new(
                        ExprKind::FnApp {
                            func: Expr::new(ExprKind::Local(lid), span),
                            args: vec![Expr::new(ExprKind::Num(pos as i128), span)],
                        },
                        span,
                    )
                })
                .collect()
        }
    };
    let dom_expr = if plan.tag_dom_exprs.len() == 1 {
        plan.tag_dom_exprs[0].clone()
    } else {
        Expr::new(ExprKind::Builtin { op: B::Times, args: plan.tag_dom_exprs.clone() }, span)
    };

    let fold_set = if let Some((mlid, pred)) = filter {
        let filt_lid = alloc(next_local);
        let filt_args = tag_args_for(filt_lid);
        let mut sub_map = msg_tag_map.to_vec();
        let mut field_locals = Vec::with_capacity(plan.tag_fields.len());
        for fk in &plan.tag_fields {
            field_locals.push((fk.clone(), alloc(next_local)));
        }
        sub_map.push((mlid, field_locals.clone()));
        let mut p = rewrite_to_count_expr(pred, plan, active_insert, &sub_map, next_local)?;
        for ((_, fl), targ) in field_locals.iter().zip(&filt_args) {
            p = super::super::try_subst_local(&p, *fl, targ)?;
        }
        Expr::new(ExprKind::SetFilter { bound: Bound { vars: BoundVars::Many(vec![filt_lid]), set: dom_expr }, pred: p }, span)
    } else {
        dom_expr
    };

    let a_lid = alloc(next_local);
    let b_lid = alloc(next_local);
    let op_lam = Expr::new(
        ExprKind::Lambda {
            params: vec![a_lid, b_lid],
            body: Expr::new(
                ExprKind::Builtin {
                    op: B::Plus,
                    args: vec![Expr::new(ExprKind::Local(a_lid), span), Expr::new(ExprKind::Local(b_lid), span)],
                },
                span,
            ),
        },
        span,
    );
    let base = Expr::new(ExprKind::Num(0), span);
    let f_lid = alloc(next_local);
    let f_args = tag_args_for(f_lid);
    let f_lam = Expr::new(ExprKind::Lambda { params: vec![f_lid], body: count_lookup_expr(plan, primed, idx, &f_args, span) }, span);
    let s_lid = alloc(next_local);
    let x_lid = alloc(next_local);
    let choose_lam = Expr::new(
        ExprKind::Lambda {
            params: vec![s_lid],
            body: Expr::new(
                ExprKind::Choose {
                    vars: BoundVars::Many(vec![x_lid]),
                    set: Some(Expr::new(ExprKind::Local(s_lid), span)),
                    body: Expr::new(ExprKind::Bool(true), span),
                },
                span,
            ),
        },
        span,
    );
    Some(Expr::new(ExprKind::Builtin { op: B::MapThenFoldSet, args: vec![op_lam, base, f_lam, choose_lam, fold_set] }, span))
}

#[allow(clippy::too_many_arguments)]
fn rewrite_buf_empty_cmp(
    plan: &MessageCountPlan,
    is_eq_empty: bool,
    primed: bool,
    idx: Option<Expr>,
    filter: Option<(LocalId, &Expr)>,
    active_insert: Option<(&Option<Expr>, LocalId)>,
    msg_tag_map: &[(LocalId, Vec<(FieldKey, LocalId)>)],
    next_local: &mut u32,
    span: Span,
) -> Option<Expr> {
    let mut tag_locals = Vec::with_capacity(plan.tag_fields.len());
    let mut tag_args = Vec::with_capacity(plan.tag_fields.len());
    let mut bounds = Vec::with_capacity(plan.tag_fields.len());
    for (fk, dom) in plan.tag_fields.iter().zip(&plan.tag_dom_exprs) {
        let tl = LocalId(*next_local);
        *next_local += 1;
        tag_locals.push((fk.clone(), tl));
        tag_args.push(Expr::new(ExprKind::Local(tl), span));
        bounds.push(Bound { vars: BoundVars::Many(vec![tl]), set: dom.clone() });
    }
    let count_e = count_lookup_expr(plan, primed, idx, &tag_args, span);
    let cond = if is_eq_empty {
        let eq0 = Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![count_e, Expr::new(ExprKind::Num(0), span)] }, span);
        if let Some((mlid, pred)) = filter {
            let mut sub_map = msg_tag_map.to_vec();
            sub_map.push((mlid, tag_locals));
            let p = rewrite_to_count_expr(pred, plan, active_insert, &sub_map, next_local)?;
            Expr::new(ExprKind::Builtin { op: B::Implies, args: vec![p, eq0] }, span)
        } else {
            eq0
        }
    } else {
        let gt0 = Expr::new(ExprKind::Builtin { op: B::Gt, args: vec![count_e, Expr::new(ExprKind::Num(0), span)] }, span);
        if let Some((mlid, pred)) = filter {
            let mut sub_map = msg_tag_map.to_vec();
            sub_map.push((mlid, tag_locals));
            let p = rewrite_to_count_expr(pred, plan, active_insert, &sub_map, next_local)?;
            Expr::new(ExprKind::And(vec![gt0, p]), span)
        } else {
            gt0
        }
    };
    if bounds.is_empty() {
        return Some(cond);
    }
    Some(Expr::new(ExprKind::Quant { kind: if is_eq_empty { QuantKind::Forall } else { QuantKind::Exists }, bounds, body: cond }, span))
}

#[allow(clippy::too_many_arguments)]
fn rewrite_quant_to_counts(
    qk: QuantKind,
    bounds: &[Bound],
    body: &Expr,
    plan: &MessageCountPlan,
    ctx: &ObsCtx<'_>,
    active_insert: Option<(&Option<Expr>, LocalId)>,
    msg_tag_map: &[(LocalId, Vec<(FieldKey, LocalId)>)],
    next_local: &mut u32,
    span: Span,
) -> Option<Expr> {
    let mut sub_map = msg_tag_map.to_vec();
    let mut new_bounds = Vec::new();
    let mut extra_guards = Vec::new();
    for b in bounds {
        if let Some((bref, filter)) = is_buf_or_filtered_buf(&b.set, ctx) {
            let idx = match bref.idx_expr {
                Some(ix) => Some(rewrite_to_count_expr(ix, plan, active_insert, &sub_map, next_local)?),
                None => None,
            };
            let BoundVars::Many(ids) = &b.vars else { return None };
            for &id in ids {
                let mut field_locals = Vec::with_capacity(plan.tag_fields.len());
                let mut tag_args = Vec::with_capacity(plan.tag_fields.len());
                for (fk, dom) in plan.tag_fields.iter().zip(&plan.tag_dom_exprs) {
                    let tl = LocalId(*next_local);
                    *next_local += 1;
                    field_locals.push((fk.clone(), tl));
                    tag_args.push(Expr::new(ExprKind::Local(tl), span));
                    new_bounds.push(Bound { vars: BoundVars::Many(vec![tl]), set: dom.clone() });
                }
                let cnt = count_lookup_expr(plan, bref.primed, idx.clone(), &tag_args, span);
                extra_guards.push(Expr::new(ExprKind::Builtin { op: B::Gt, args: vec![cnt, Expr::new(ExprKind::Num(0), span)] }, span));
                if let Some((flid, fpred)) = filter {
                    let mut f_map = sub_map.clone();
                    f_map.push((flid, field_locals.clone()));
                    extra_guards.push(rewrite_to_count_expr(fpred, plan, active_insert, &f_map, next_local)?);
                }
                sub_map.push((id, field_locals));
            }
        } else {
            let ns = rewrite_to_count_expr(&b.set, plan, active_insert, &sub_map, next_local)?;
            sub_map.retain(|(l, _)| !b.vars.locals().contains(l));
            new_bounds.push(Bound { vars: b.vars.clone(), set: ns });
        }
    }
    let new_body = rewrite_to_count_expr(body, plan, active_insert, &sub_map, next_local)?;
    let combined_body = if extra_guards.is_empty() {
        new_body
    } else {
        let g = if extra_guards.len() == 1 { extra_guards.pop().unwrap() } else { Expr::new(ExprKind::And(extra_guards), span) };
        match qk {
            QuantKind::Exists => Expr::new(ExprKind::And(vec![g, new_body]), span),
            QuantKind::Forall => Expr::new(ExprKind::Builtin { op: B::Implies, args: vec![g, new_body] }, span),
        }
    };
    if new_bounds.is_empty() {
        return Some(combined_body);
    }
    Some(Expr::new(ExprKind::Quant { kind: qk, bounds: new_bounds, body: combined_body }, span))
}

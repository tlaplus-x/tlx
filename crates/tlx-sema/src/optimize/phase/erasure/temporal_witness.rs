//! Direct-component fairness subscript validation and source-derived
//! `fairSubPreserved` change witnesses for `ErasedTemporalCertificate`.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use crate::{
    builtins::Builtin as B,
    hir::*,
    optimize::lean::literal,
    optimize::phase::{
        expr_structurally_eq,
        sym_totality::{Shape, TotalityChecker},
        try_subst_at_bounded, variable, Branch, MAX_SUBST_DEPTH,
    },
};

use super::record_fields::{
    branch_record_binding, collect_reads, extract_var_field_read, PartialRecordPlan, ReadCoord, RecordBranchBinding,
};

/// A retained state coordinate appearing directly as a component of a fairness
/// subscript `sub`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum SubAtom {
    Var(VarId),
    Field(VarId, Arc<str>),
}

/// Result of structurally classifying a fairness subscript `sub` relative to a
/// candidate erasure plan `(omitted_whole, partial)`.
pub(super) enum SubAnalysis {
    /// Every hidden coordinate in `sub` appears only as a direct tuple
    /// component (whole variable or fixed-schema record field), so
    /// `sub' ≠ sub ↔ (retained_sub' ≠ retained_sub ∨ hidden_component_changed)`
    /// holds independently of the unprimed hidden state.
    Direct { retained_atoms: Vec<SubAtom>, extra_retained_exprs: Vec<Expr>, mentions_hidden: bool },
    /// A computed expression inside `sub` (e.g. `h /\ y`) reads at least one
    /// hidden coordinate; those coordinates must be forced live.
    ComputedHidden { force_live: Vec<ReadCoord> },
    /// Opaque or unanalyzable subscript expression; refuse certification.
    Unsupported,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ScalarLit {
    Int(i32),
    Bool(bool),
    Str(String),
}

/// Source-derived witness proving that a concrete `Next` branch changes at
/// least one retained component of a hidden-referencing fairness subscript.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ChangeWitness {
    /// Explicit `u' /= u`, `~(u' = u)`, `~(UNCHANGED u)`, or `u' \in S \ {u}`.
    DirectNeq { atom: SubAtom },
    /// Explicit `~(UNCHANGED <<u_1, ..., u_r>>)` where every `u_i` is in `retained_atoms`.
    NegUnchangedTuple { atoms: Vec<SubAtom> },
    /// Pre-guard `place = pre` and post-update `place' = post` with `pre ≠ post`.
    DistinctLit { atom: SubAtom, proj: Option<String>, pre: ScalarLit, post: ScalarLit },
    /// Pre-guard `place /= lit` (or `~(place = lit)`) and post-update `place' = lit`.
    GuardNeqLit { atom: SubAtom, proj: Option<String>, lit_desc: String },
    /// Boolean toggle `place' = ~place` on a `Shape::Bool` coordinate.
    BoolToggle { atom: SubAtom, proj: Option<String> },
    /// Integer affine shift `place' = place + constant` (`constant ≠ 0`) or
    /// `place' = constant - place` (`constant` odd).
    IntShift { atom: SubAtom, proj: Option<String>, neg_u: bool, constant: i32 },
    /// Sequence length change (`Append`, non-empty `Concat`, or guarded `Tail`).
    SeqLenShift { atom: SubAtom, proj: Option<String>, delta: i32 },
    /// Set/element membership toggle (`pre_in == false`: `¬P(place) ∧ P(place')`;
    /// `pre_in == true`: `P(place) ∧ ¬P(place')`).
    PredDistinguish { atom: SubAtom, proj: Option<String>, pre_in: bool, desc: String },
}

pub(super) fn reads_independent_of_hidden(
    e: &Expr,
    omitted_whole: &[VarId],
    partial: &BTreeMap<VarId, PartialRecordPlan>,
    schemas: &BTreeMap<VarId, BTreeSet<Arc<str>>>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
) -> bool {
    let mut reads = BTreeSet::new();
    if !collect_reads(e, schemas, opaque_vars, false, &mut reads) {
        return false;
    }
    for r in reads {
        match r {
            ReadCoord::Whole(v) => {
                if omitted_whole.contains(&v) || partial.contains_key(&v) {
                    return false;
                }
            }
            ReadCoord::Field(v, f) => {
                if omitted_whole.contains(&v) || partial.get(&v).is_some_and(|p| p.dead_fields.contains(&f)) {
                    return false;
                }
            }
        }
    }
    true
}

fn flatten_sub_components<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match &*e.kind {
        ExprKind::Tuple(es) => {
            for item in es {
                flatten_sub_components(item, out);
            }
        }
        _ => out.push(e),
    }
}

pub(super) fn analyze_fair_sub(
    sub: &Expr,
    omitted_whole: &[VarId],
    partial: &BTreeMap<VarId, PartialRecordPlan>,
    schemas: &BTreeMap<VarId, BTreeSet<Arc<str>>>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
) -> SubAnalysis {
    let mut components = Vec::new();
    flatten_sub_components(sub, &mut components);
    let mut retained_atoms = Vec::new();
    let mut extra_retained_exprs = Vec::new();
    let mut mentions_hidden = false;
    let mut force_live = Vec::new();

    for comp in components {
        if let ExprKind::Var(v) = &*comp.kind {
            if omitted_whole.contains(v) {
                mentions_hidden = true;
            } else if let Some(plan) = partial.get(v) {
                mentions_hidden = true;
                for f in &plan.live_fields {
                    let atom = SubAtom::Field(*v, f.clone());
                    if !retained_atoms.contains(&atom) {
                        retained_atoms.push(atom);
                    }
                }
            } else {
                let atom = SubAtom::Var(*v);
                if !retained_atoms.contains(&atom) {
                    retained_atoms.push(atom);
                }
            }
            continue;
        }
        if let Some((v, f)) = extract_var_field_read(comp) {
            if schemas.contains_key(&v) {
                if omitted_whole.contains(&v) || partial.get(&v).is_some_and(|p| p.dead_fields.contains(&f)) {
                    mentions_hidden = true;
                } else {
                    let atom = SubAtom::Field(v, f);
                    if !retained_atoms.contains(&atom) {
                        retained_atoms.push(atom);
                    }
                }
                continue;
            }
        }
        if reads_independent_of_hidden(comp, omitted_whole, partial, schemas, opaque_vars) {
            extra_retained_exprs.push(comp.clone());
            continue;
        }
        // Computed expression mentioning a hidden coordinate: hidden state can
        // change whether `comp' ≠ comp` even on frame branches, so force every
        // hidden coordinate read by `comp` live.
        let mut reads = BTreeSet::new();
        if !collect_reads(comp, schemas, opaque_vars, false, &mut reads) {
            return SubAnalysis::Unsupported;
        }
        for r in reads {
            match r {
                ReadCoord::Whole(v) if omitted_whole.contains(&v) || partial.contains_key(&v) => {
                    force_live.push(ReadCoord::Whole(v));
                }
                ReadCoord::Field(v, f) if omitted_whole.contains(&v) || partial.get(&v).is_some_and(|p| p.dead_fields.contains(&f)) => {
                    if schemas.contains_key(&v) {
                        force_live.push(ReadCoord::Field(v, f));
                    } else {
                        force_live.push(ReadCoord::Whole(v));
                    }
                }
                _ => {}
            }
        }
    }

    if !force_live.is_empty() {
        return SubAnalysis::ComputedHidden { force_live };
    }
    SubAnalysis::Direct { retained_atoms, extra_retained_exprs, mentions_hidden }
}

fn extract_unchanged_vars(e: &Expr, out: &mut Vec<VarId>) -> bool {
    match &*e.kind {
        ExprKind::Var(v) => {
            if !out.contains(v) {
                out.push(*v);
            }
            true
        }
        ExprKind::Tuple(es) => es.iter().all(|item| extract_unchanged_vars(item, out)),
        _ => false,
    }
}

fn as_scalar_lit(e: &Expr) -> Option<ScalarLit> {
    match &*e.kind {
        ExprKind::Bool(b) => Some(ScalarLit::Bool(*b)),
        ExprKind::Str(s) => Some(ScalarLit::Str(s.to_string())),
        ExprKind::Num(n) => i32::try_from(*n).ok().map(ScalarLit::Int),
        ExprKind::Builtin { op: B::Neg, args } if args.len() == 1 => {
            if let ExprKind::Num(n) = &*args[0].kind {
                n.checked_neg().and_then(|v| i32::try_from(v).ok()).map(ScalarLit::Int)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_any_lit(e: &Expr) -> bool {
    as_scalar_lit(e).is_some() || matches!(&*e.kind, ExprKind::CfgLiteral(_))
}

fn i32_lit(e: &Expr) -> Option<i32> {
    match as_scalar_lit(e) {
        Some(ScalarLit::Int(n)) => Some(n),
        _ => None,
    }
}

fn find_guard_distinct_lit(branch: &Branch, place: &Expr, post: &Expr) -> Option<Result<ScalarLit, String>> {
    let post_scalar = as_scalar_lit(post);
    for t in &branch.terms {
        match &*t.kind {
            ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
                let other = if expr_structurally_eq(&args[0], place) {
                    Some(&args[1])
                } else if expr_structurally_eq(&args[1], place) {
                    Some(&args[0])
                } else {
                    None
                };
                if let (Some(o), Some(ps)) = (other, &post_scalar) {
                    if let Some(pre) = as_scalar_lit(o) {
                        if std::mem::discriminant(&pre) == std::mem::discriminant(ps) && pre != *ps {
                            return Some(Ok(pre));
                        }
                    }
                }
            }
            ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => {
                if (expr_structurally_eq(&args[0], place) && expr_structurally_eq(&args[1], post))
                    || (expr_structurally_eq(&args[1], place) && expr_structurally_eq(&args[0], post))
                {
                    return Some(Err(format!("{post:#?}")));
                }
            }
            ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
                if let ExprKind::Builtin { op: B::Eq, args: eq_args } = &*args[0].kind {
                    if eq_args.len() == 2
                        && ((expr_structurally_eq(&eq_args[0], place) && expr_structurally_eq(&eq_args[1], post))
                            || (expr_structurally_eq(&eq_args[1], place) && expr_structurally_eq(&eq_args[0], post)))
                    {
                        return Some(Err(format!("{post:#?}")));
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn branch_has_guard_mem(branch: &Branch, elem: &Expr, set: &Expr, want_in: bool) -> bool {
    branch.terms.iter().any(|t| match &*t.kind {
        ExprKind::Builtin { op: B::In, args } if want_in && args.len() == 2 => {
            expr_structurally_eq(&args[0], elem) && expr_structurally_eq(&args[1], set)
        }
        ExprKind::Builtin { op: B::NotIn, args } if !want_in && args.len() == 2 => {
            expr_structurally_eq(&args[0], elem) && expr_structurally_eq(&args[1], set)
        }
        ExprKind::Builtin { op: B::Not, args } if !want_in && args.len() == 1 => match &*args[0].kind {
            ExprKind::Builtin { op: B::In, args: in_args } if in_args.len() == 2 => {
                expr_structurally_eq(&in_args[0], elem) && expr_structurally_eq(&in_args[1], set)
            }
            _ => false,
        },
        _ => false,
    })
}

fn branch_has_guard_nonempty_seq(branch: &Branch, place: &Expr) -> bool {
    branch.terms.iter().any(|t| match &*t.kind {
        ExprKind::Builtin { op: B::Gt, args } if args.len() == 2 => {
            matches!(&*args[0].kind, ExprKind::Builtin { op: B::Len, args: la } if la.len() == 1 && expr_structurally_eq(&la[0], place))
                && matches!(&*args[1].kind, ExprKind::Num(0))
        }
        ExprKind::Builtin { op: B::Ge, args } if args.len() == 2 => {
            matches!(&*args[0].kind, ExprKind::Builtin { op: B::Len, args: la } if la.len() == 1 && expr_structurally_eq(&la[0], place))
                && matches!(&*args[1].kind, ExprKind::Num(n) if *n >= 1)
        }
        ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => {
            (expr_structurally_eq(&args[0], place) && matches!(&*args[1].kind, ExprKind::Tuple(es) if es.is_empty()))
                || (expr_structurally_eq(&args[1], place) && matches!(&*args[0].kind, ExprKind::Tuple(es) if es.is_empty()))
        }
        _ => false,
    })
}

fn expr_change_witness(
    branch: &Branch,
    atom: &SubAtom,
    proj: Option<String>,
    place: &Expr,
    rhs: &Expr,
    place_shape: Option<&Shape>,
) -> Option<ChangeWitness> {
    // Boolean negation `~place`
    if let ExprKind::Builtin { op: B::Not, args } = &*rhs.kind {
        if args.len() == 1 && expr_structurally_eq(&args[0], place) && matches!(place_shape, Some(Shape::Bool)) {
            return Some(ChangeWitness::BoolToggle { atom: atom.clone(), proj });
        }
    }
    // Non-zero arithmetic shift `place + c`, `c + place`, `place - c`, or odd `c - place`
    if let ExprKind::Builtin { op: B::Plus, args } = &*rhs.kind {
        if args.len() == 2 {
            if expr_structurally_eq(&args[0], place) {
                if let Some(c) = i32_lit(&args[1]).filter(|&c| c != 0) {
                    return Some(ChangeWitness::IntShift { atom: atom.clone(), proj, neg_u: false, constant: c });
                }
            }
            if expr_structurally_eq(&args[1], place) {
                if let Some(c) = i32_lit(&args[0]).filter(|&c| c != 0) {
                    return Some(ChangeWitness::IntShift { atom: atom.clone(), proj, neg_u: false, constant: c });
                }
            }
        }
    }
    if let ExprKind::Builtin { op: B::Minus, args } = &*rhs.kind {
        if args.len() == 2 {
            if expr_structurally_eq(&args[0], place) {
                if let Some(c) = i32_lit(&args[1]).and_then(|v| v.checked_neg()).filter(|&c| c != 0) {
                    return Some(ChangeWitness::IntShift { atom: atom.clone(), proj, neg_u: false, constant: c });
                }
            }
            if expr_structurally_eq(&args[1], place) {
                if let Some(c) = i32_lit(&args[0]).filter(|&c| c % 2 != 0) {
                    return Some(ChangeWitness::IntShift { atom: atom.clone(), proj, neg_u: true, constant: c });
                }
            }
        }
    }
    // Literal assignment disjoint from unprimed guard (`u = a /\ u' = b`, `u /= b /\ u' = b`)
    if is_any_lit(rhs) {
        if let Some(found) = find_guard_distinct_lit(branch, place, rhs) {
            return Some(match found {
                Ok(pre) => ChangeWitness::DistinctLit { atom: atom.clone(), proj, pre, post: as_scalar_lit(rhs)? },
                Err(lit_desc) => ChangeWitness::GuardNeqLit { atom: atom.clone(), proj, lit_desc },
            });
        }
    }
    // Set insert with `e \notin place` guard (`place \cup {e}` or `{e} \cup place`)
    if let ExprKind::Builtin { op: B::Cup, args } = &*rhs.kind {
        if args.len() == 2 {
            let singleton = if expr_structurally_eq(&args[0], place) {
                match &*args[1].kind {
                    ExprKind::SetEnum(es) if es.len() == 1 => Some(&es[0]),
                    _ => None,
                }
            } else if expr_structurally_eq(&args[1], place) {
                match &*args[0].kind {
                    ExprKind::SetEnum(es) if es.len() == 1 => Some(&es[0]),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(elem) = singleton {
                if branch_has_guard_mem(branch, elem, place, false) {
                    return Some(ChangeWitness::PredDistinguish {
                        atom: atom.clone(),
                        proj,
                        pre_in: false,
                        desc: format!("elem {elem:#?}"),
                    });
                }
            }
        }
    }
    // Set remove with `e \in place` guard (`place \ {e}`)
    if let ExprKind::Builtin { op: B::SetMinus, args } = &*rhs.kind {
        if args.len() == 2 && expr_structurally_eq(&args[0], place) {
            if let ExprKind::SetEnum(es) = &*args[1].kind {
                if es.len() == 1 && branch_has_guard_mem(branch, &es[0], place, true) {
                    return Some(ChangeWitness::PredDistinguish {
                        atom: atom.clone(),
                        proj,
                        pre_in: true,
                        desc: format!("elem {:#?}", es[0]),
                    });
                }
            }
        }
    }
    // Sequence `Append(place, _)`, `place \o <<nonempty>>`, or guarded `Tail(place)`
    if let ExprKind::Builtin { op: B::Append, args } = &*rhs.kind {
        if args.len() == 2 && expr_structurally_eq(&args[0], place) {
            return Some(ChangeWitness::SeqLenShift { atom: atom.clone(), proj, delta: 1 });
        }
    }
    if let ExprKind::Builtin { op: B::Concat, args } = &*rhs.kind {
        if args.len() == 2 {
            let added = if expr_structurally_eq(&args[0], place) {
                match &*args[1].kind {
                    ExprKind::Tuple(es) if !es.is_empty() => i32::try_from(es.len()).ok(),
                    _ => None,
                }
            } else if expr_structurally_eq(&args[1], place) {
                match &*args[0].kind {
                    ExprKind::Tuple(es) if !es.is_empty() => i32::try_from(es.len()).ok(),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(delta) = added {
                return Some(ChangeWitness::SeqLenShift { atom: atom.clone(), proj, delta });
            }
        }
    }
    if let ExprKind::Builtin { op: B::Tail, args } = &*rhs.kind {
        if args.len() == 1 && expr_structurally_eq(&args[0], place) && branch_has_guard_nonempty_seq(branch, place) {
            return Some(ChangeWitness::SeqLenShift { atom: atom.clone(), proj, delta: -1 });
        }
    }
    // Single-update `EXCEPT`: `[place EXCEPT ![k] = v_new]`
    if proj.is_none() {
        if let ExprKind::Except { base, updates } = &*rhs.kind {
            if expr_structurally_eq(base, place) && updates.len() == 1 {
                let (path, upd_rhs) = &updates[0];
                if path.len() == 1 {
                    let (sub_place, proj_desc) = match &path[0] {
                        ExceptKey::Field(f) => {
                            (Expr::new(ExprKind::Field { record: place.clone(), field: f.clone() }, rhs.span), format!("field:{f}"))
                        }
                        ExceptKey::Index(args) => {
                            (Expr::new(ExprKind::FnApp { func: place.clone(), args: args.clone() }, rhs.span), format!("index:{args:#?}"))
                        }
                    };
                    if let Some(resolved) = try_subst_at_bounded(upd_rhs, &sub_place, MAX_SUBST_DEPTH) {
                        return expr_change_witness(branch, atom, Some(proj_desc), &sub_place, &resolved, None);
                    }
                }
            }
        }
    }
    None
}

fn find_var_change_witness(branch: &Branch, u: VarId, totality: &TotalityChecker<'_>) -> Option<ChangeWitness> {
    let atom = SubAtom::Var(u);
    let place = Expr::new(ExprKind::Var(u), Span::default());
    let u_shape = totality.var_shapes().get(u.idx());
    for term in &branch.terms {
        match &*term.kind {
            ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => {
                if (variable(&args[0], true) == Some(u) && variable(&args[1], false) == Some(u))
                    || (variable(&args[0], false) == Some(u) && variable(&args[1], true) == Some(u))
                {
                    return Some(ChangeWitness::DirectNeq { atom });
                }
            }
            ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => match &*args[0].kind {
                ExprKind::Builtin { op: B::Eq, args: eq_args } if eq_args.len() == 2 => {
                    if (variable(&eq_args[0], true) == Some(u) && variable(&eq_args[1], false) == Some(u))
                        || (variable(&eq_args[0], false) == Some(u) && variable(&eq_args[1], true) == Some(u))
                    {
                        return Some(ChangeWitness::DirectNeq { atom });
                    }
                }
                ExprKind::Builtin { op: B::Unchanged, args: uargs } if uargs.len() == 1 => {
                    let mut uvars = Vec::new();
                    if extract_unchanged_vars(&uargs[0], &mut uvars) && uvars == [u] {
                        return Some(ChangeWitness::DirectNeq { atom });
                    }
                }
                _ => {}
            },
            ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 && variable(&args[0], true) == Some(u) => {
                if let Some(w) = expr_change_witness(branch, &atom, None, &place, &args[1], u_shape) {
                    return Some(w);
                }
            }
            ExprKind::Builtin { op: B::In, args } if args.len() == 2 && variable(&args[0], true) == Some(u) => {
                if let ExprKind::Builtin { op: B::SetMinus, args: margs } = &*args[1].kind {
                    if margs.len() == 2 {
                        if let ExprKind::SetEnum(es) = &*margs[1].kind {
                            if es.iter().any(|x| variable(x, false) == Some(u)) {
                                return Some(ChangeWitness::DirectNeq { atom });
                            }
                        }
                    }
                }
                if branch_has_guard_mem(branch, &place, &args[1], false) {
                    return Some(ChangeWitness::PredDistinguish { atom, proj: None, pre_in: false, desc: format!("set {:#?}", args[1]) });
                }
            }
            _ => {}
        }
    }
    None
}

/// Find a source-derived witness proving that `branch` changes at least one
/// retained component in `retained_atoms`.
pub(super) fn find_branch_change_witness(
    branch: &Branch,
    retained_atoms: &[SubAtom],
    partial: &BTreeMap<VarId, PartialRecordPlan>,
    schemas: &BTreeMap<VarId, BTreeSet<Arc<str>>>,
    totality: &TotalityChecker<'_>,
) -> Option<ChangeWitness> {
    // 1. Check `~(UNCHANGED <<u_1, ..., u_r>>)` where EVERY `u_i` is in `retained_atoms`.
    for term in &branch.terms {
        if let ExprKind::Builtin { op: B::Not, args } = &*term.kind {
            if args.len() == 1 {
                if let ExprKind::Builtin { op: B::Unchanged, args: uargs } = &*args[0].kind {
                    if uargs.len() == 1 {
                        let mut uvars = Vec::new();
                        if extract_unchanged_vars(&uargs[0], &mut uvars)
                            && !uvars.is_empty()
                            && uvars.iter().all(|v| retained_atoms.contains(&SubAtom::Var(*v)))
                        {
                            return Some(if uvars.len() == 1 {
                                ChangeWitness::DirectNeq { atom: SubAtom::Var(uvars[0]) }
                            } else {
                                ChangeWitness::NegUnchangedTuple { atoms: uvars.into_iter().map(SubAtom::Var).collect() }
                            });
                        }
                    }
                }
            }
        }
    }
    // 2. Check individual retained components (whole vars and fixed-schema record fields).
    for atom in retained_atoms {
        match atom {
            SubAtom::Var(u) => {
                if let Some(w) = find_var_change_witness(branch, *u, totality) {
                    return Some(w);
                }
            }
            SubAtom::Field(v, f) => {
                let schema = partial.get(v).map(|p| &p.schema).or_else(|| schemas.get(v));
                if let Some(schema) = schema {
                    if let Some(RecordBranchBinding::Assign { decomposed, .. }) = branch_record_binding(branch, *v, schema, true) {
                        if let Some(new_val) = decomposed.fields.get(f) {
                            let old = Expr::new(
                                ExprKind::Field { record: Expr::new(ExprKind::Var(*v), Span::default()), field: f.clone() },
                                Span::default(),
                            );
                            if let Some(w) = expr_change_witness(branch, atom, None, &old, new_val, None) {
                                return Some(w);
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

/// Lean-encoded source witness for `branchStep` and `fairSubPreserved`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum LeanWitness {
    DirectNeq { slot: usize },
    NegUnchangedTuple { slots: Vec<usize> },
    DistinctLit { slot: usize, proj: Option<usize>, pre: ScalarLit, post: ScalarLit },
    GuardNeqLit { slot: usize, proj: Option<usize>, lit_id: usize },
    BoolToggle { slot: usize, proj: Option<usize> },
    IntShift { slot: usize, proj: Option<usize>, neg_u: bool, constant: i32 },
    SeqLenShift { slot: usize, proj: Option<usize>, delta: i32 },
    PredDistinguish { slot: usize, proj: Option<usize>, pre_in: bool, pred_id: usize },
}

fn val_expr_at(slot: usize, proj: Option<usize>, state: &str, w: &str) -> String {
    match proj {
        None => format!("sem.varVal {slot} {state}"),
        Some(pid) => format!("sem.projVal {pid} c {w} (sem.varVal {slot} {state})"),
    }
}

fn scalar_lit_pred(val: &str, lit: &ScalarLit) -> String {
    match lit {
        ScalarLit::Int(n) => format!("sem.asInt ({val}) = some ({n})"),
        ScalarLit::Bool(b) => format!("sem.asBool ({val}) = some {b}"),
        ScalarLit::Str(s) => format!("sem.asStr ({val}) = some {}", literal(s)),
    }
}

impl LeanWitness {
    /// Render the source-conjunct predicate embedded in `branchStep b c d choice`.
    pub(super) fn render_prop(&self) -> String {
        match self {
            Self::DirectNeq { slot } => format!("(sem.varVal {slot} c ≠ sem.varVal {slot} d)"),
            Self::NegUnchangedTuple { slots } => {
                let parts: Vec<String> = slots.iter().map(|s| format!("sem.varVal {s} c ≠ sem.varVal {s} d")).collect();
                format!("({})", parts.join(" ∨ "))
            }
            Self::DistinctLit { slot, proj, pre, post } => {
                let vc = val_expr_at(*slot, *proj, "c", "choice.2");
                let vd = val_expr_at(*slot, *proj, "d", "choice.2");
                format!("({} ∧ {})", scalar_lit_pred(&vc, pre), scalar_lit_pred(&vd, post))
            }
            Self::GuardNeqLit { slot, proj, lit_id } => {
                let vc = val_expr_at(*slot, *proj, "c", "choice.2");
                let vd = val_expr_at(*slot, *proj, "d", "choice.2");
                format!("({vc} ≠ sem.litVal {lit_id} ∧ {vd} = sem.litVal {lit_id})")
            }
            Self::BoolToggle { slot, proj } => {
                let vc = val_expr_at(*slot, *proj, "c", "choice.2");
                let vd = val_expr_at(*slot, *proj, "d", "choice.2");
                format!("(∃ bv : Bool, sem.asBool ({vc}) = some bv ∧ sem.asBool ({vd}) = some (!bv))")
            }
            Self::IntShift { slot, proj, neg_u, constant } => {
                let vc = val_expr_at(*slot, *proj, "c", "choice.2");
                let vd = val_expr_at(*slot, *proj, "d", "choice.2");
                let rhs = if *neg_u { format!("({constant}) - n") } else { format!("n + ({constant})") };
                format!("(∃ n : Int, sem.asInt ({vc}) = some n ∧ sem.asInt ({vd}) = some ({rhs}))")
            }
            Self::SeqLenShift { slot, proj, delta } => {
                let vc = val_expr_at(*slot, *proj, "c", "choice.2");
                let vd = val_expr_at(*slot, *proj, "d", "choice.2");
                format!("(∃ n : Int, sem.seqLen ({vc}) = some n ∧ sem.seqLen ({vd}) = some (n + ({delta})))")
            }
            Self::PredDistinguish { slot, proj, pre_in, pred_id } => {
                let vc = val_expr_at(*slot, *proj, "c", "choice.2");
                let vd = val_expr_at(*slot, *proj, "d", "choice.2");
                if *pre_in {
                    format!("(sem.predVal {pred_id} c choice.2 ({vc}) ∧ ¬ sem.predVal {pred_id} c choice.2 ({vd}))")
                } else {
                    format!("(¬ sem.predVal {pred_id} c choice.2 ({vc}) ∧ sem.predVal {pred_id} c choice.2 ({vd}))")
                }
            }
        }
    }

    /// Render a tactic block proving `False` given `hw : <self.render_prop()>`
    /// and `hnsub : ¬ fairSub sem ⟨k, _⟩ c d` where `fair_slots` are the
    /// right-associated disjunct slots of `fairSub` (with `has_extra_tail`
    /// indicating a trailing `∨ sem.fairSub id c d`).
    pub(super) fn render_refutation(&self, hw_expr: &str, fair_slots: &[usize], has_extra_tail: bool) -> String {
        let total_disj = fair_slots.len() + usize::from(has_extra_tail);
        let inject = |slot: usize, hne: &str| -> String {
            let idx = fair_slots.iter().position(|&s| s == slot).expect("witness slot in fairSub");
            wrap_or_disjunct(hne, idx, total_disj)
        };
        let eq_lift = |proj: Option<usize>| -> String {
            match proj {
                None => "heq".to_string(),
                Some(pid) => format!("(congrArg (sem.projVal {pid} c w.2) heq)"),
            }
        };
        match self {
            Self::DirectNeq { slot } => {
                format!("exact absurd ({}) hnsub", inject(*slot, hw_expr))
            }
            Self::NegUnchangedTuple { slots } => {
                let mut lines = Vec::new();
                let names: Vec<String> = (0..slots.len()).map(|i| format!("hd{i}")).collect();
                lines.push(format!("rcases {hw_expr} with {}", names.join(" | ")));
                for (i, &slot) in slots.iter().enumerate() {
                    let h = inject(slot, &names[i]);
                    lines.push(format!("      · exact absurd ({h}) hnsub"));
                }
                lines.join("\n")
            }
            Self::DistinctLit { slot, proj, .. } => {
                let lift = eq_lift(*proj);
                let h = inject(*slot, "hne");
                format!(
                    "have hw := {hw_expr}; have hne : sem.varVal {slot} c ≠ sem.varVal {slot} d := by {{ intro heq; have h1 := hw.1; rw [{lift}] at h1; exact absurd (Option.some.inj (h1.symm.trans hw.2)) (by decide) }}; exact absurd ({h}) hnsub"
                )
            }
            Self::GuardNeqLit { slot, proj, .. } => {
                let lift = eq_lift(*proj);
                let h = inject(*slot, "hne");
                format!(
                    "have hw := {hw_expr}; have hne : sem.varVal {slot} c ≠ sem.varVal {slot} d := by {{ intro heq; exact hw.1 ({lift}.trans hw.2) }}; exact absurd ({h}) hnsub"
                )
            }
            Self::BoolToggle { slot, proj } => {
                let lift = eq_lift(*proj);
                let h = inject(*slot, "hne");
                format!(
                    "rcases {hw_expr} with ⟨bv, h1, h2⟩; have hne : sem.varVal {slot} c ≠ sem.varVal {slot} d := by {{ intro heq; rw [{lift}] at h1; have h3 := Option.some.inj (h1.symm.trans h2); cases bv <;> cases h3 }}; exact absurd ({h}) hnsub"
                )
            }
            Self::IntShift { slot, proj, .. } | Self::SeqLenShift { slot, proj, .. } => {
                let lift = eq_lift(*proj);
                let h = inject(*slot, "hne");
                format!(
                    "rcases {hw_expr} with ⟨n, h1, h2⟩; have hne : sem.varVal {slot} c ≠ sem.varVal {slot} d := by {{ intro heq; rw [{lift}] at h1; have h3 := Option.some.inj (h1.symm.trans h2); omega }}; exact absurd ({h}) hnsub"
                )
            }
            Self::PredDistinguish { slot, proj, pre_in, .. } => {
                let lift = eq_lift(*proj);
                let h = inject(*slot, "hne");
                let body = if *pre_in {
                    format!("have h1 := hw.1; rw [{lift}] at h1; exact hw.2 h1")
                } else {
                    format!("have h1 := hw.1; rw [{lift}] at h1; exact h1 hw.2")
                };
                format!(
                    "have hw := {hw_expr}; have hne : sem.varVal {slot} c ≠ sem.varVal {slot} d := by {{ intro heq; {body} }}; exact absurd ({h}) hnsub"
                )
            }
        }
    }
}

fn wrap_or_disjunct(inner: &str, idx: usize, total: usize) -> String {
    let mut cur = if idx + 1 < total { format!("Or.inl ({inner})") } else { inner.to_string() };
    for _ in 0..idx {
        cur = format!("Or.inr ({cur})");
    }
    cur
}

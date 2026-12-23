//! Structural variable-role and group-sort inference for fresh-slot allocator
//! symmetry (`FreshAllocSymCertificate.lean`).
//!
//! Infers `gAlloc`, `tblVar`, `emptyAtom`, optional `lastVar`, `mapDefaults`,
//! and `elemFixedVars` purely from normalized `Init` branches and generator
//! structure — never hardcoding variable, constant, or sort names.

use std::collections::BTreeMap;

use tlx_front::cfg::CfgValue;

use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::optimize::phase::equiv_sym::{expr_as_key_free_atom, expr_as_single_group, AtomKey, GroupInfo, MovedKeys};
use crate::Program;

#[derive(Clone, Debug)]
pub(super) struct MapDefaultInfo {
    pub(super) var: VarId,
    pub(super) outer_sort: Option<usize>,
    pub(super) default_atom: AtomKey,
}

#[derive(Clone, Debug)]
pub(super) struct ElemFixedInfo {
    pub(super) var: VarId,
    pub(super) outer_sort: Option<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum WitnessSourceInfo {
    MapSource { var: VarId, outer_sort: Option<usize>, val_path: Vec<AtomKey>, empty_atom: AtomKey },
    SetSource { var: VarId, outer_sort: Option<usize>, key_path: Vec<AtomKey>, val_path: Vec<AtomKey> },
}

#[derive(Clone, Debug)]
pub(super) struct FreshAllocSchema {
    pub(super) g_alloc: usize,
    pub(super) tbl_var: VarId,
    pub(super) empty_atom: AtomKey,
    pub(super) last_var: Option<(VarId, AtomKey)>,
    pub(super) retained: Vec<bool>,
    pub(super) map_defaults: Vec<MapDefaultInfo>,
    pub(super) elem_fixed_vars: Vec<ElemFixedInfo>,
}

/// Check that the runtime generator set contains the full symmetric group `S_n`
/// acting exclusively on sort `g_idx` (fixing all other sorts pointwise).
pub(super) fn sort_has_full_sym_in_generators(g_idx: usize, n: usize, generators: &[Vec<Vec<usize>>]) -> bool {
    if !(2..=7).contains(&n) {
        return false;
    }
    let mut pure_gens: Vec<Vec<usize>> = Vec::new();
    for gen in generators {
        if gen.len() <= g_idx || gen[g_idx].len() != n {
            return false;
        }
        let others_id = gen.iter().enumerate().all(|(i, tbl)| i == g_idx || tbl.iter().enumerate().all(|(k, &v)| k == v));
        if others_id {
            pure_gens.push(gen[g_idx].clone());
        }
    }
    if pure_gens.is_empty() {
        return false;
    }
    // Verify the pure generators on sort `g_idx` generate all of `S_n` (`n <= 7`, `7! = 5040`).
    let target: usize = (1..=n).product();
    crate::optimize::phase::bounded_perm_group_order(n, &pure_gens, target) == Some(target)
}

/// Structural init-expression classification for one state variable.
#[derive(Clone, Debug, PartialEq, Eq)]
enum InitRole {
    FlatMap { sort: usize, default_atom: AtomKey },
    OuterMap { outer_sort: usize, inner_sort: usize, default_atom: AtomKey },
    FlatEmptySet,
    OuterEmptySet { outer_sort: usize },
    ScalarAtom { atom: AtomKey },
}

fn classify_init_expr(e: &Expr, groups: &[GroupInfo], consts: &BTreeMap<ConstId, &CfgValue>, all_keys: &MovedKeys) -> Option<InitRole> {
    if let Some(atom) = expr_as_key_free_atom(e, consts, all_keys) {
        return Some(InitRole::ScalarAtom { atom });
    }
    if matches!(&*e.kind, ExprKind::SetEnum(xs) if xs.is_empty()) {
        return Some(InitRole::FlatEmptySet);
    }
    if let ExprKind::FnConstruct { bounds, body } = &*e.kind {
        if bounds.len() == 1 && bounds[0].vars.locals().len() == 1 {
            let g1 = expr_as_single_group(&bounds[0].set, groups, consts)?;
            if let Some(atom) = expr_as_key_free_atom(body, consts, all_keys) {
                return Some(InitRole::FlatMap { sort: g1, default_atom: atom });
            }
            if matches!(&*body.kind, ExprKind::SetEnum(xs) if xs.is_empty()) {
                return Some(InitRole::OuterEmptySet { outer_sort: g1 });
            }
            if let ExprKind::FnConstruct { bounds: inner_b, body: inner_body } = &*body.kind {
                if inner_b.len() == 1 && inner_b[0].vars.locals().len() == 1 {
                    let g2 = expr_as_single_group(&inner_b[0].set, groups, consts)?;
                    let atom = expr_as_key_free_atom(inner_body, consts, all_keys)?;
                    return Some(InitRole::OuterMap { outer_sort: g1, inner_sort: g2, default_atom: atom });
                }
            }
        }
    }
    None
}

/// Partition a flattened `Init` branch's conjuncts into `(inits, guards)` using
/// one canonical rule shared by schema inference, lowering, and validation:
/// - The first `v = rhs` (or `rhs = v`) for each variable `v` becomes `inits[v]`.
/// - Any subsequent `v = rhs2` (or `rhs2 = v`) becomes the semantically
///   equivalent guard `inits[v] = rhs2`, keeping repeated constant
///   initializations variable-free while letting validation reject any
///   state-variable-referencing duplicate.
/// - All other conjuncts remain in `guards`.
pub(super) fn partition_init_conjuncts(conjuncts: &[Expr], num_vars: usize) -> Option<(Vec<Expr>, Vec<Expr>)> {
    let mut eqs: Vec<Option<Expr>> = vec![None; num_vars];
    let mut guards: Vec<Expr> = Vec::new();
    for c in conjuncts {
        if let ExprKind::Builtin { op: B::Eq, args } = &*c.kind {
            if args.len() == 2 {
                let matched = if let ExprKind::Var(v) = &*args[0].kind {
                    Some((*v, &args[1]))
                } else if let ExprKind::Var(v) = &*args[1].kind {
                    Some((*v, &args[0]))
                } else {
                    None
                };
                if let Some((v, rhs)) = matched {
                    if let Some(first_rhs) = &eqs[v.idx()] {
                        guards.push(Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![first_rhs.clone(), rhs.clone()] }, c.span));
                    } else {
                        eqs[v.idx()] = Some(rhs.clone());
                    }
                    continue;
                }
            }
        }
        guards.push(c.clone());
    }
    let inits: Vec<Expr> = eqs.into_iter().collect::<Option<Vec<_>>>()?;
    Some((inits, guards))
}

/// Infer all candidate `(g_alloc, tbl_var)` schemas consistent with `Init`,
/// `retained` view mask, and `generators` (requiring full `S_{g_alloc}`).
pub(super) fn infer_candidate_schemas(
    program: &Program,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    consts: &BTreeMap<ConstId, &CfgValue>,
    generators: &[Vec<Vec<usize>>],
    init_var_exprs: &[Vec<Expr>],
    retained_vars: Option<&[VarId]>,
) -> Vec<FreshAllocSchema> {
    let nvars = program.vars.len();
    if nvars == 0 || init_var_exprs.is_empty() {
        return Vec::new();
    }
    let retained: Vec<bool> = match retained_vars {
        None => vec![true; nvars],
        Some(rv) => {
            let mut flags = vec![false; nvars];
            for &v in rv {
                if v.idx() >= nvars {
                    return Vec::new();
                }
                flags[v.idx()] = true;
            }
            flags
        }
    };

    // Every init branch must assign each variable the same structural role.
    let mut roles: Vec<InitRole> = Vec::with_capacity(nvars);
    for vi in 0..nvars {
        let Some(first_role) = classify_init_expr(&init_var_exprs[0][vi], groups, consts, all_keys) else {
            return Vec::new();
        };
        for branch_eqs in &init_var_exprs[1..] {
            let Some(r) = classify_init_expr(&branch_eqs[vi], groups, consts, all_keys) else {
                return Vec::new();
            };
            if r != first_role {
                return Vec::new();
            }
        }
        roles.push(first_role);
    }

    let mut out = Vec::new();
    for (tbl_idx, role) in roles.iter().enumerate() {
        let InitRole::FlatMap { sort: g_alloc, default_atom: empty_atom } = role else { continue };
        if groups[*g_alloc].keys.is_empty() || !sort_has_full_sym_in_generators(*g_alloc, groups[*g_alloc].keys.len(), generators) {
            continue;
        }
        let mut last_var: Option<(VarId, AtomKey)> = None;
        let mut map_defaults = Vec::new();
        let mut elem_fixed_vars = Vec::new();
        let mut ok = true;
        for (vi, r) in roles.iter().enumerate() {
            let vid = VarId(vi as u32);
            if vi == tbl_idx {
                continue;
            }
            match r {
                InitRole::ScalarAtom { atom } => {
                    if last_var.is_some() {
                        ok = false;
                        break;
                    }
                    last_var = Some((vid, atom.clone()));
                }
                InitRole::FlatMap { sort, default_atom } if sort == g_alloc => {
                    map_defaults.push(MapDefaultInfo { var: vid, outer_sort: None, default_atom: default_atom.clone() });
                }
                InitRole::OuterMap { outer_sort, inner_sort, default_atom } if inner_sort == g_alloc && outer_sort != g_alloc => {
                    map_defaults.push(MapDefaultInfo { var: vid, outer_sort: Some(*outer_sort), default_atom: default_atom.clone() });
                }
                InitRole::FlatEmptySet => {
                    elem_fixed_vars.push(ElemFixedInfo { var: vid, outer_sort: None });
                }
                InitRole::OuterEmptySet { outer_sort } if outer_sort != g_alloc => {
                    elem_fixed_vars.push(ElemFixedInfo { var: vid, outer_sort: Some(*outer_sort) });
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            continue;
        }
        // Only tbl_var and optional last_var may be omitted from VIEW.
        let view_ok = (0..nvars).all(|vi| retained[vi] || vi == tbl_idx || last_var.as_ref().is_some_and(|(lv, _)| lv.idx() == vi));
        if !view_ok {
            continue;
        }
        out.push(FreshAllocSchema {
            g_alloc: *g_alloc,
            tbl_var: VarId(tbl_idx as u32),
            empty_atom: empty_atom.clone(),
            last_var,
            retained: retained.clone(),
            map_defaults,
            elem_fixed_vars,
        });
    }
    out
}

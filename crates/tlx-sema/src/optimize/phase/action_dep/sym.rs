//! Shared symmetry-generator context, atom permutation algebra, and spec-check
//! purity helpers consumed by `sweepline` and `por` passes (`CODE-08`).

use std::collections::BTreeMap;

use tlx_front::cfg::{CfgValue, Config};

use crate::hir::{Expr, VarId};
use crate::Program;

use super::super::domain::{cfg_atom, Atom};
use super::super::hir_util::{exprs_are_transitively_pure, PurityPolicy};
use super::super::spec::{full_product_generators, CheckSpec, ScalarsetLayout, SymGroup};
use super::slots::SlotStep;

/// Active symmetry group context supplied when certifying orbit-compatible
/// reductions (`SweepLineCertificate.lean` and `StubbornPorCertificate.lean`).
#[derive(Clone, Debug, Default)]
pub struct SymContext {
    /// Certified full permutation groups (`Model`, `Str`, `Int`).
    pub groups: Vec<SymGroup>,
    /// Explicit atom-level permutation generators (for constant-stabilizing
    /// subgroups or explicit symmetry groups). Each entry lists `(a, pi(a))`.
    pub extra_generators: Vec<Vec<(CfgValue, CfgValue)>>,
    /// Per-variable `Int`-scalarset layouts when any `SymGroupKind::Int` group
    /// is active (`None` means no `Int` positions permute).
    pub var_layouts: Option<Vec<ScalarsetLayout>>,
}

/// One atom-level symmetry generator bijection.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct AtomPerm {
    fwd: BTreeMap<Atom, Atom>,
    inv: BTreeMap<Atom, Atom>,
}

impl AtomPerm {
    pub(in crate::optimize::phase) fn from_pairs(pairs: Vec<(Atom, Atom)>) -> Option<Self> {
        let mut fwd = BTreeMap::new();
        let mut inv = BTreeMap::new();
        for (a, b) in pairs {
            if fwd.insert(a.clone(), b.clone()).is_some() || inv.insert(b, a).is_some() {
                return None;
            }
        }
        // Every mapped image must also appear in the domain so `fwd` is closed.
        if fwd.keys().count() != inv.keys().count() || !fwd.values().all(|v| fwd.contains_key(v)) {
            return None;
        }
        Some(Self { fwd, inv })
    }

    pub(in crate::optimize::phase) fn apply(&self, atom: &Atom, allow_int: bool) -> Atom {
        match atom {
            Atom::Bool(_) => atom.clone(),
            Atom::Num(_) if !allow_int => atom.clone(),
            _ => self.fwd.get(atom).cloned().unwrap_or_else(|| atom.clone()),
        }
    }

    pub(in crate::optimize::phase) fn apply_inv(&self, atom: &Atom, allow_int: bool) -> Atom {
        match atom {
            Atom::Bool(_) => atom.clone(),
            Atom::Num(_) if !allow_int => atom.clone(),
            _ => self.inv.get(atom).cloned().unwrap_or_else(|| atom.clone()),
        }
    }

    pub(in crate::optimize::phase) fn moves_int(&self) -> bool {
        self.fwd.keys().any(|a| matches!(a, Atom::Num(_)))
    }
}

/// Build the generating set of atom permutations represented by `sym`.
pub(in crate::optimize::phase) fn build_sym_generators(sym: &SymContext) -> Option<Vec<AtomPerm>> {
    let mut gens = Vec::new();
    let mut group_atoms: Vec<Vec<Atom>> = Vec::new();
    for g in &sym.groups {
        let atoms = g.to_atoms()?;
        if atoms.len() >= 2 {
            group_atoms.push(atoms);
        }
    }
    if !group_atoms.is_empty() {
        let sizes: Vec<usize> = group_atoms.iter().map(Vec::len).collect();
        for gen_tables in full_product_generators(&sizes)? {
            let mut pairs = Vec::new();
            for (atoms, table) in group_atoms.iter().zip(gen_tables.iter()) {
                for (i, &img) in table.iter().enumerate() {
                    if img != i {
                        pairs.push((atoms[i].clone(), atoms[img].clone()));
                    }
                }
            }
            if !pairs.is_empty() {
                gens.push(AtomPerm::from_pairs(pairs)?);
            }
        }
    }
    for raw_gen in &sym.extra_generators {
        if raw_gen.is_empty() {
            continue;
        }
        let mut pairs = Vec::with_capacity(raw_gen.len());
        for (a, b) in raw_gen {
            pairs.push((cfg_atom(a)?, cfg_atom(b)?));
        }
        gens.push(AtomPerm::from_pairs(pairs)?);
    }
    Some(gens)
}

pub(in crate::optimize::phase) fn leaf_is_plain_int(sym: &SymContext, has_int_sym: bool, var: VarId, path: &[SlotStep]) -> bool {
    if !has_int_sym {
        return true;
    }
    let Some(layouts) = &sym.var_layouts else {
        return false;
    };
    let Some(mut cur) = layouts.get(var.idx()) else {
        return false;
    };
    for step in path {
        cur = match (cur, step) {
            (ScalarsetLayout::Plain, _) => return true,
            (ScalarsetLayout::Func { range, .. }, SlotStep::Index(_)) => range.as_ref(),
            (ScalarsetLayout::Record(fs), SlotStep::Field(f)) => fs.get(f).unwrap_or(&ScalarsetLayout::Plain),
            _ => return false,
        };
    }
    matches!(cur, ScalarsetLayout::Plain)
}

pub(in crate::optimize::phase) fn map_dom_allows_int_perm(
    sym: &SymContext,
    has_int_sym: bool,
    var: VarId,
    depth_idx: usize,
) -> Option<bool> {
    if !has_int_sym {
        return Some(false);
    }
    let layouts = sym.var_layouts.as_ref()?;
    let mut cur = layouts.get(var.idx())?;
    for _ in 0..depth_idx {
        cur = match cur {
            ScalarsetLayout::Plain => return Some(false),
            ScalarsetLayout::Func { range, .. } => range.as_ref(),
            _ => return None,
        };
    }
    match cur {
        ScalarsetLayout::Plain => Some(false),
        ScalarsetLayout::Func { dom, .. } => Some(dom.has_int_key()),
        _ => None,
    }
}

/// Convert a semantic scalar [`Atom`] to a runtime-portable [`CfgValue`].
pub(in crate::optimize::phase) fn atom_to_cfg(atom: &Atom) -> Option<CfgValue> {
    match atom {
        Atom::Num(n) => i64::try_from(*n).ok().map(CfgValue::Int),
        Atom::Bool(b) => Some(CfgValue::Bool(*b)),
        Atom::Str(s) => Some(CfgValue::Str(s.as_ref().to_owned())),
        Atom::Model(m) => Some(CfgValue::ModelValue(m.as_ref().to_owned())),
    }
}

/// Verify that all safety/constraint expressions in `spec` are transitively pure
/// (no side effects or exploration-order dependencies like `TLCGet("level")`).
/// State-level checks reject all temporal forms including `[A]_v`; action-level
/// checks (`action_constraints` and `action_props`) permit `[A]_v` (`BoxAction`)
/// while still rejecting `ENABLED`, `[]`, `<>`, `~>`, `<A>_v`, fairness, and
/// temporal quantification.
pub(in crate::optimize::phase) fn spec_checks_are_pure(program: &Program, cfg: &Config, spec: CheckSpec<'_>) -> bool {
    let Some(redirect) = super::super::cfg_def_redirects(program, cfg) else {
        return false;
    };
    let state_exprs: Vec<&Expr> = [spec.invariants, spec.init_props, spec.constraints].into_iter().flatten().collect();
    let action_exprs: Vec<&Expr> = [spec.action_constraints, spec.action_props].into_iter().flatten().collect();
    let mut budget = 4096usize;
    exprs_are_transitively_pure(
        program,
        cfg,
        &redirect,
        &state_exprs,
        PurityPolicy { reject_temporal: true, allow_box_action: false },
        &mut budget,
    ) && exprs_are_transitively_pure(
        program,
        cfg,
        &redirect,
        &action_exprs,
        PurityPolicy { reject_temporal: true, allow_box_action: true },
        &mut budget,
    )
}

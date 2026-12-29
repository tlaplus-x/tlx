//! Progress-measure candidate discovery, `action_dep` effect lowering, and
//! symmetry orbit-invariance verification for `SweepLineCertificate.lean`.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::hir::{Expr, LocalId, VarId};
use crate::Program;

use super::super::action_dep::{
    analyze_action_footprint, ActionFootprint, NormalizedAction, SlotEffect, SlotLayout, SlotLayoutConfig, SlotRef, SlotStep, SlotTree,
};
use super::super::domain::{cfg_atom, Atom};
use super::super::nonneg::{init_establishes_func, init_establishes_nonneg_path};
use super::super::spec::{full_product_generators, ScalarsetLayout, SymGroupKind};
use super::super::{Branch, EvalCtx};
use super::{atom_to_cfg, ProgressPlan, ProgressTerm, SweepLineFilter, SweepLineSymContext};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LeanNatOp {
    Keep,
    AddConst(i32),
    AddNonNeg,
    GuardedGe,
    Assign,
}

impl LeanNatOp {
    fn from_effect(eff: &SlotEffect) -> Self {
        match eff {
            SlotEffect::Unchanged => Self::Keep,
            SlotEffect::NatDelta { min_delta, max_delta } if min_delta == max_delta => Self::AddConst(*min_delta),
            SlotEffect::NatDelta { min_delta, .. } if *min_delta >= 0 => Self::AddNonNeg,
            SlotEffect::NatMonotone => Self::GuardedGe,
            _ => Self::Assign,
        }
    }

    fn is_monotone(self) -> bool {
        match self {
            Self::Keep | Self::AddNonNeg | Self::GuardedGe => true,
            Self::AddConst(d) => d >= 0,
            Self::Assign => false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LeanSetOp {
    Keep,
    SetUnion,
    Assign,
}

impl LeanSetOp {
    fn from_effect(eff: &SlotEffect) -> Self {
        match eff {
            SlotEffect::Unchanged => Self::Keep,
            SlotEffect::SetUnion { .. } => Self::SetUnion,
            _ => Self::Assign,
        }
    }

    fn is_monotone(self) -> bool {
        matches!(self, Self::Keep | Self::SetUnion)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LeanDomOp {
    Keep,
    DomGrow,
    Assign,
}

impl LeanDomOp {
    fn from_effect(eff: &SlotEffect) -> Self {
        match eff {
            SlotEffect::Unchanged => Self::Keep,
            SlotEffect::FuncDomGrow { .. } => Self::DomGrow,
            _ => Self::Assign,
        }
    }

    fn is_monotone(self) -> bool {
        matches!(self, Self::Keep | Self::DomGrow)
    }
}

/// Complete lowered analysis ready for `SweepLineCertificate.lean` emission.
pub(super) struct SweepLineAnalysis {
    pub plan: ProgressPlan,
    pub action_names: Vec<String>,
    pub nat_count: usize,
    pub set_count: usize,
    pub dom_count: usize,
    pub data_count: usize,
    pub gen_count: usize,
    /// Per-action lowered `NatOp` table (`act_count × nat_count`).
    pub act_nat_ops: Vec<Vec<LeanNatOp>>,
    /// Per-action lowered `SetOp` table (`act_count × set_count`).
    pub act_set_ops: Vec<Vec<LeanSetOp>>,
    /// Per-action lowered `DomOp` table (`act_count × dom_count`).
    pub act_dom_ops: Vec<Vec<LeanDomOp>>,
    /// Per-generator slot permutations and inverses (`gen_count × slot_count`).
    pub nat_perm: Vec<Vec<usize>>,
    pub nat_perm_inv: Vec<Vec<usize>>,
    pub set_perm: Vec<Vec<usize>>,
    pub set_perm_inv: Vec<Vec<usize>>,
    pub dom_perm: Vec<Vec<usize>>,
    pub dom_perm_inv: Vec<Vec<usize>>,
}

/// One atom-level symmetry generator bijection.
#[derive(Clone, Debug)]
struct AtomPerm {
    fwd: BTreeMap<Atom, Atom>,
    inv: BTreeMap<Atom, Atom>,
}

impl AtomPerm {
    fn from_pairs(pairs: Vec<(Atom, Atom)>) -> Option<Self> {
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

    fn apply(&self, atom: &Atom, allow_int: bool) -> Atom {
        match atom {
            Atom::Bool(_) => atom.clone(),
            Atom::Num(_) if !allow_int => atom.clone(),
            _ => self.fwd.get(atom).cloned().unwrap_or_else(|| atom.clone()),
        }
    }

    fn apply_inv(&self, atom: &Atom, allow_int: bool) -> Atom {
        match atom {
            Atom::Bool(_) => atom.clone(),
            Atom::Num(_) if !allow_int => atom.clone(),
            _ => self.inv.get(atom).cloned().unwrap_or_else(|| atom.clone()),
        }
    }

    fn moves_int(&self) -> bool {
        self.fwd.keys().any(|a| matches!(a, Atom::Num(_)))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct SlotCoord {
    var: VarId,
    keys: Vec<Atom>,
    field: Option<Arc<str>>,
}

struct SelectedSlot {
    coord: SlotCoord,
    slot: SlotRef,
    int_key_depths: Vec<bool>,
}

pub(super) fn analyze(
    program: &Program,
    ctx: EvalCtx<'_>,
    init_branches: &[Branch],
    actions: &[NormalizedAction],
    sym: &SweepLineSymContext,
    filter: &SweepLineFilter,
) -> Option<SweepLineAnalysis> {
    if program.vars.is_empty() || actions.is_empty() {
        return None;
    }
    let sym_gens = build_sym_generators(sym)?;
    let has_int_sym = sym.groups.iter().any(|g| g.kind == SymGroupKind::Int) || sym_gens.iter().any(AtomPerm::moves_int);

    let action_refs: Vec<(&Expr, &BTreeMap<LocalId, Atom>)> = actions.iter().map(|a| (&a.expr, &a.aliases)).collect();
    let layout = SlotLayout::build(program, ctx, init_branches, &action_refs, None, SlotLayoutConfig::multi_dim())?;
    let fps: Vec<ActionFootprint> =
        actions.iter().map(|act| analyze_action_footprint(program, ctx, &layout, &act.expr, &act.aliases)).collect();

    let mut collector = TermCollector {
        ctx,
        init_branches,
        fps: &fps,
        sym,
        sym_gens: &sym_gens,
        has_int_sym,
        filter,
        terms: Vec::new(),
        descriptions: Vec::new(),
        nat_slots: Vec::new(),
        set_slots: Vec::new(),
        dom_slots: Vec::new(),
    };

    for (v_idx, tree) in layout.var_slots.iter().enumerate() {
        let var = VarId(v_idx as u32);
        let var_name = &program.vars[v_idx].name;
        collector.collect_var_terms(var, var_name, tree);
    }

    let TermCollector { terms, descriptions, nat_slots, set_slots, dom_slots, .. } = collector;

    if terms.is_empty() || (nat_slots.is_empty() && set_slots.is_empty() && dom_slots.is_empty()) {
        return None;
    }

    let (nat_perm, nat_perm_inv) = build_slot_perms(&nat_slots, &sym_gens)?;
    let (set_perm, set_perm_inv) = build_slot_perms(&set_slots, &sym_gens)?;
    let (dom_perm, dom_perm_inv) = build_slot_perms(&dom_slots, &sym_gens)?;

    let act_nat_ops: Vec<Vec<LeanNatOp>> =
        fps.iter().map(|fp| nat_slots.iter().map(|s| LeanNatOp::from_effect(fp.effect(s.slot))).collect()).collect();
    let act_set_ops: Vec<Vec<LeanSetOp>> =
        fps.iter().map(|fp| set_slots.iter().map(|s| LeanSetOp::from_effect(fp.effect(s.slot))).collect()).collect();
    let act_dom_ops: Vec<Vec<LeanDomOp>> =
        fps.iter().map(|fp| dom_slots.iter().map(|s| LeanDomOp::from_effect(fp.effect(s.slot))).collect()).collect();

    // Sanity-check every lowered table against Lean's exact decidable invariants.
    if !act_nat_ops.iter().all(|row| row.iter().all(|op| op.is_monotone()))
        || !act_set_ops.iter().all(|row| row.iter().all(|op| op.is_monotone()))
        || !act_dom_ops.iter().all(|row| row.iter().all(|op| op.is_monotone()))
    {
        return None;
    }

    // Account for every lowered state slot not faithfully carried in `nats` or
    // `sets` (all unselected Phase/Nat/Set/Data leaves plus `FuncDomCard` range
    // payloads whose domain alone is carried in `doms`), so equal-progress
    // states with different residual observations always remain distinct in Lean.
    let selected_exact: BTreeSet<SlotRef> = nat_slots.iter().chain(set_slots.iter()).map(|s| s.slot).collect();
    let total_slots = layout.phase_slot_count() + layout.nat_count + layout.set_count + layout.data_count;
    let data_count = total_slots.saturating_sub(selected_exact.len());

    Some(SweepLineAnalysis {
        plan: ProgressPlan { terms, descriptions },
        action_names: actions.iter().map(|a| a.name.clone()).collect(),
        nat_count: nat_slots.len(),
        set_count: set_slots.len(),
        dom_count: dom_slots.len(),
        data_count,
        gen_count: sym_gens.len(),
        act_nat_ops,
        act_set_ops,
        act_dom_ops,
        nat_perm,
        nat_perm_inv,
        set_perm,
        set_perm_inv,
        dom_perm,
        dom_perm_inv,
    })
}

fn build_sym_generators(sym: &SweepLineSymContext) -> Option<Vec<AtomPerm>> {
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

fn build_slot_perms(slots: &[SelectedSlot], gens: &[AtomPerm]) -> Option<(Vec<Vec<usize>>, Vec<Vec<usize>>)> {
    let mut index_of: BTreeMap<&SlotCoord, usize> = BTreeMap::new();
    for (idx, s) in slots.iter().enumerate() {
        if index_of.insert(&s.coord, idx).is_some() {
            return None;
        }
    }
    let mut fwd_all = Vec::with_capacity(gens.len());
    let mut inv_all = Vec::with_capacity(gens.len());
    for g in gens {
        let mut fwd = Vec::with_capacity(slots.len());
        let mut inv = Vec::with_capacity(slots.len());
        for s in slots {
            let mapped_fwd = SlotCoord {
                var: s.coord.var,
                keys: s.coord.keys.iter().zip(&s.int_key_depths).map(|(k, &ok)| g.apply(k, ok)).collect(),
                field: s.coord.field.clone(),
            };
            let mapped_inv = SlotCoord {
                var: s.coord.var,
                keys: s.coord.keys.iter().zip(&s.int_key_depths).map(|(k, &ok)| g.apply_inv(k, ok)).collect(),
                field: s.coord.field.clone(),
            };
            fwd.push(*index_of.get(&mapped_fwd)?);
            inv.push(*index_of.get(&mapped_inv)?);
        }
        for i in 0..slots.len() {
            if inv[fwd[i]] != i || fwd[inv[i]] != i {
                return None;
            }
        }
        fwd_all.push(fwd);
        inv_all.push(inv);
    }
    Some((fwd_all, inv_all))
}

fn leaf_is_plain_int(sym: &SweepLineSymContext, has_int_sym: bool, var: VarId, path: &[SlotStep]) -> bool {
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

fn map_dom_allows_int_perm(sym: &SweepLineSymContext, has_int_sym: bool, var: VarId, depth_idx: usize) -> Option<bool> {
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

fn keys_closed_under_gens(keys: &BTreeSet<Atom>, gens: &[AtomPerm], allow_int: bool) -> bool {
    gens.iter().all(|g| {
        keys.iter().all(|k| {
            let img = g.apply(k, allow_int);
            let pre = g.apply_inv(k, allow_int);
            keys.contains(&img) && keys.contains(&pre)
        })
    })
}

fn nat_slot_monotone_and_active(fps: &[ActionFootprint], slot: SlotRef) -> (bool, bool) {
    let mut any_write = false;
    for fp in fps {
        let eff = fp.effect(slot);
        let op = LeanNatOp::from_effect(eff);
        if !op.is_monotone() {
            return (false, false);
        }
        if eff.is_write() {
            any_write = true;
        }
    }
    (true, any_write)
}

fn set_slot_monotone_and_active(fps: &[ActionFootprint], slot: SlotRef) -> (bool, bool) {
    let mut any_write = false;
    for fp in fps {
        let eff = fp.effect(slot);
        if !LeanSetOp::from_effect(eff).is_monotone() {
            return (false, false);
        }
        if eff.is_write() {
            any_write = true;
        }
    }
    (true, any_write)
}

fn dom_slot_monotone_and_growing(fps: &[ActionFootprint], slot: SlotRef) -> bool {
    let mut any_grow = false;
    for fp in fps {
        match fp.effect(slot) {
            SlotEffect::Unchanged => {}
            SlotEffect::FuncDomGrow { may_grow } => {
                if *may_grow {
                    any_grow = true;
                }
            }
            _ => return false,
        }
    }
    any_grow
}

struct TermCollector<'a> {
    ctx: EvalCtx<'a>,
    init_branches: &'a [Branch],
    fps: &'a [ActionFootprint],
    sym: &'a SweepLineSymContext,
    sym_gens: &'a [AtomPerm],
    has_int_sym: bool,
    filter: &'a SweepLineFilter,
    terms: Vec<ProgressTerm>,
    descriptions: Vec<String>,
    nat_slots: Vec<SelectedSlot>,
    set_slots: Vec<SelectedSlot>,
    dom_slots: Vec<SelectedSlot>,
}

impl TermCollector<'_> {
    fn nat_leaf_eligible(&self, var: VarId, path: &[SlotStep], slot: SlotRef) -> (bool, bool) {
        let (mono, active) = nat_slot_monotone_and_active(self.fps, slot);
        if !mono
            || !leaf_is_plain_int(self.sym, self.has_int_sym, var, path)
            || !init_establishes_nonneg_path(self.ctx.domains, self.init_branches, var, path)
        {
            return (false, false);
        }
        (true, active)
    }

    fn collect_var_terms(&mut self, var: VarId, var_name: &str, tree: &SlotTree) {
        match tree {
            SlotTree::Scalar(slot) => self.collect_scalar_term(var, var_name, *slot),
            SlotTree::Record(fields) => self.collect_record_terms(var, var_name, fields),
            SlotTree::Map(entries) => self.collect_map_terms(var, var_name, entries),
        }
    }

    fn collect_scalar_term(&mut self, var: VarId, var_name: &str, slot: SlotRef) {
        if !self.filter.allows_var(var) {
            return;
        }
        match slot {
            SlotRef::Nat(_) | SlotRef::Data(_) => {
                let (ok, active) = self.nat_leaf_eligible(var, &[], slot);
                if ok && active {
                    self.terms.push(ProgressTerm::ScalarVar { var });
                    self.descriptions.push(var_name.to_owned());
                    self.nat_slots.push(SelectedSlot {
                        coord: SlotCoord { var, keys: Vec::new(), field: None },
                        slot,
                        int_key_depths: Vec::new(),
                    });
                    return;
                }
                if matches!(slot, SlotRef::Data(_))
                    && dom_slot_monotone_and_growing(self.fps, slot)
                    && init_establishes_func(self.ctx.domains, self.init_branches, var)
                {
                    self.terms.push(ProgressTerm::FuncDomCard { var });
                    self.descriptions.push(format!("|DOMAIN {var_name}|"));
                    self.dom_slots.push(SelectedSlot {
                        coord: SlotCoord { var, keys: Vec::new(), field: None },
                        slot,
                        int_key_depths: Vec::new(),
                    });
                }
            }
            SlotRef::Set(_) => {
                let (mono, active) = set_slot_monotone_and_active(self.fps, slot);
                if mono && active {
                    self.terms.push(ProgressTerm::SetCard { var, map_depth: 0 });
                    self.descriptions.push(format!("|{var_name}|"));
                    self.set_slots.push(SelectedSlot {
                        coord: SlotCoord { var, keys: Vec::new(), field: None },
                        slot,
                        int_key_depths: Vec::new(),
                    });
                }
            }
            SlotRef::Phase(_) => {}
        }
    }

    fn collect_record_terms(&mut self, var: VarId, var_name: &str, fields: &BTreeMap<Arc<str>, SlotTree>) {
        for (fname, child) in fields {
            if !self.filter.allows_record_field(var, fname) {
                continue;
            }
            let SlotTree::Scalar(slot @ (SlotRef::Nat(_) | SlotRef::Data(_))) = child else { continue };
            let path = [SlotStep::Field(fname.clone())];
            let (ok, active) = self.nat_leaf_eligible(var, &path, *slot);
            if ok && active {
                self.terms.push(ProgressTerm::RecordField { var, field: fname.clone() });
                self.descriptions.push(format!("{var_name}.{fname}"));
                self.nat_slots.push(SelectedSlot {
                    coord: SlotCoord { var, keys: Vec::new(), field: Some(fname.clone()) },
                    slot: *slot,
                    int_key_depths: Vec::new(),
                });
            }
        }
    }

    fn collect_map_terms(&mut self, var: VarId, var_name: &str, entries: &BTreeMap<Atom, SlotTree>) {
        if entries.is_empty() {
            return;
        }
        let Some(allow_int_0) = map_dom_allows_int_perm(self.sym, self.has_int_sym, var, 0) else {
            return;
        };
        let outer_keys: BTreeSet<Atom> = entries.keys().cloned().collect();
        if !keys_closed_under_gens(&outer_keys, self.sym_gens, allow_int_0) {
            self.collect_fixed_1d_map_keys(var, var_name, entries, allow_int_0);
            return;
        }
        let nodes: Vec<(Vec<Atom>, &SlotTree)> = entries.iter().map(|(k, t)| (vec![k.clone()], t)).collect();
        let mut int_depths = vec![allow_int_0];
        let mut level_keys = vec![outer_keys];
        let Some((depth, leaves)) = self.peel_uniform_maps(var, nodes, 1, &mut int_depths, &mut level_keys) else {
            return;
        };
        match leaves {
            UniformMapLeaves::Scalars(flat) => {
                if !self.collect_uniform_scalar_map(var, var_name, depth, &int_depths, flat) && depth == 1 {
                    self.collect_fixed_1d_map_keys(var, var_name, entries, allow_int_0);
                }
            }
            UniformMapLeaves::Records { fields, entries: recs } => {
                self.collect_uniform_record_map(var, var_name, depth, &int_depths, &level_keys, &fields, &recs);
            }
        }
    }

    fn peel_uniform_maps<'b>(
        &self,
        var: VarId,
        nodes: Vec<(Vec<Atom>, &'b SlotTree)>,
        depth: u8,
        int_depths: &mut Vec<bool>,
        level_keys: &mut Vec<BTreeSet<Atom>>,
    ) -> Option<(u8, UniformMapLeaves<'b>)> {
        if nodes.is_empty() {
            return None;
        }
        if nodes.iter().all(|(_, t)| matches!(t, SlotTree::Scalar(_))) {
            let leaves = nodes
                .into_iter()
                .filter_map(|(ks, t)| match t {
                    SlotTree::Scalar(s) => Some((ks, *s)),
                    _ => None,
                })
                .collect();
            return Some((depth, UniformMapLeaves::Scalars(leaves)));
        }
        if let SlotTree::Record(first_rec) = nodes[0].1 {
            let fields: Vec<Arc<str>> = first_rec.keys().cloned().collect();
            let uniform = nodes
                .iter()
                .all(|(_, t)| matches!(t, SlotTree::Record(fs) if fs.len() == fields.len() && fields.iter().all(|f| fs.contains_key(f))));
            if !uniform {
                return None;
            }
            let recs = nodes
                .into_iter()
                .filter_map(|(ks, t)| match t {
                    SlotTree::Record(fs) => Some((ks, fs)),
                    _ => None,
                })
                .collect();
            return Some((depth, UniformMapLeaves::Records { fields, entries: recs }));
        }
        if depth >= 2 {
            return None;
        }
        let SlotTree::Map(first_inner) = nodes[0].1 else { return None };
        if first_inner.is_empty() {
            return None;
        }
        let allow_int = map_dom_allows_int_perm(self.sym, self.has_int_sym, var, depth as usize)?;
        let key_set: BTreeSet<Atom> = first_inner.keys().cloned().collect();
        if !keys_closed_under_gens(&key_set, self.sym_gens, allow_int) {
            return None;
        }
        let uniform = nodes
            .iter()
            .all(|(_, t)| matches!(t, SlotTree::Map(m) if m.len() == key_set.len() && key_set.iter().all(|k| m.contains_key(k))));
        if !uniform {
            return None;
        }
        int_depths.push(allow_int);
        level_keys.push(key_set);
        let mut next_nodes = Vec::with_capacity(nodes.len() * first_inner.len());
        for (prefix, t) in nodes {
            let SlotTree::Map(m) = t else { unreachable!() };
            for (k, child) in m {
                let mut ks = prefix.clone();
                ks.push(k.clone());
                next_nodes.push((ks, child));
            }
        }
        self.peel_uniform_maps(var, next_nodes, depth + 1, int_depths, level_keys)
    }

    fn collect_uniform_scalar_map(
        &mut self,
        var: VarId,
        var_name: &str,
        depth: u8,
        int_depths: &[bool],
        flat: Vec<(Vec<Atom>, SlotRef)>,
    ) -> bool {
        if !self.filter.allows_var(var) {
            return false;
        }
        let stars = "[*]".repeat(depth as usize);
        if flat.iter().all(|(_, s)| matches!(s, SlotRef::Nat(_) | SlotRef::Data(_))) {
            let mut all_ok = true;
            let mut any_active = false;
            for (ks, s) in &flat {
                let path: Vec<SlotStep> = ks.iter().cloned().map(SlotStep::Index).collect();
                let (ok, active) = self.nat_leaf_eligible(var, &path, *s);
                if !ok {
                    all_ok = false;
                    break;
                }
                any_active |= active;
            }
            if all_ok && any_active {
                self.terms.push(ProgressTerm::MapSum { var, depth });
                self.descriptions.push(format!("sum({var_name}{stars})"));
                for (ks, s) in flat {
                    self.nat_slots.push(SelectedSlot {
                        coord: SlotCoord { var, keys: ks, field: None },
                        slot: s,
                        int_key_depths: int_depths.to_vec(),
                    });
                }
                return true;
            }
        }
        if flat.iter().all(|(_, s)| matches!(s, SlotRef::Set(_))) {
            let mut all_mono = true;
            let mut any_active = false;
            for &(_, s) in &flat {
                let (mono, active) = set_slot_monotone_and_active(self.fps, s);
                if !mono {
                    all_mono = false;
                    break;
                }
                any_active |= active;
            }
            if all_mono && any_active {
                self.terms.push(ProgressTerm::SetCard { var, map_depth: depth });
                self.descriptions.push(format!("sum(|{var_name}{stars}|)"));
                for (ks, s) in flat {
                    self.set_slots.push(SelectedSlot {
                        coord: SlotCoord { var, keys: ks, field: None },
                        slot: s,
                        int_key_depths: int_depths.to_vec(),
                    });
                }
                return true;
            }
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_uniform_record_map(
        &mut self,
        var: VarId,
        var_name: &str,
        depth: u8,
        int_depths: &[bool],
        level_keys: &[BTreeSet<Atom>],
        fields: &[Arc<str>],
        recs: &[(Vec<Atom>, &BTreeMap<Arc<str>, SlotTree>)],
    ) {
        let stars = "[*]".repeat(depth as usize);
        for fname in fields {
            if !self.filter.allows_map_field(var, fname, depth, level_keys, self.ctx) {
                continue;
            }
            let mut all_ok = true;
            let mut any_active = false;
            let mut field_slots = Vec::with_capacity(recs.len());
            for (ks, fs) in recs {
                let SlotTree::Scalar(s @ (SlotRef::Nat(_) | SlotRef::Data(_))) = &fs[fname] else {
                    all_ok = false;
                    break;
                };
                let mut path: Vec<SlotStep> = ks.iter().cloned().map(SlotStep::Index).collect();
                path.push(SlotStep::Field(fname.clone()));
                let (ok, active) = self.nat_leaf_eligible(var, &path, *s);
                if !ok {
                    all_ok = false;
                    break;
                }
                any_active |= active;
                field_slots.push((ks.clone(), *s));
            }
            if all_ok && any_active {
                self.terms.push(ProgressTerm::MapRecordFieldSum { var, field: fname.clone(), depth });
                self.descriptions.push(format!("sum({var_name}{stars}.{fname})"));
                for (ks, s) in field_slots {
                    self.nat_slots.push(SelectedSlot {
                        coord: SlotCoord { var, keys: ks, field: Some(fname.clone()) },
                        slot: s,
                        int_key_depths: int_depths.to_vec(),
                    });
                }
            }
        }
    }

    fn collect_fixed_1d_map_keys(&mut self, var: VarId, var_name: &str, entries: &BTreeMap<Atom, SlotTree>, allow_int_0: bool) {
        if !self.filter.allows_var(var) || !entries.values().all(|t| matches!(t, SlotTree::Scalar(SlotRef::Nat(_) | SlotRef::Data(_)))) {
            return;
        }
        for (k, child) in entries {
            let SlotTree::Scalar(s) = *child else { continue };
            let is_fixed = self.sym_gens.iter().all(|g| g.apply(k, allow_int_0) == *k && g.apply_inv(k, allow_int_0) == *k);
            if !is_fixed {
                continue;
            }
            let path = [SlotStep::Index(k.clone())];
            let (ok, active) = self.nat_leaf_eligible(var, &path, s);
            if ok && active {
                if let Some(cfg_key) = atom_to_cfg(k) {
                    self.descriptions.push(format!("{var_name}[{}]", format_atom(k)));
                    self.terms.push(ProgressTerm::MapKey { var, key: cfg_key });
                    self.nat_slots.push(SelectedSlot {
                        coord: SlotCoord { var, keys: vec![k.clone()], field: None },
                        slot: s,
                        int_key_depths: vec![allow_int_0],
                    });
                }
            }
        }
    }
}

enum UniformMapLeaves<'a> {
    Scalars(Vec<(Vec<Atom>, SlotRef)>),
    Records { fields: Vec<Arc<str>>, entries: Vec<(Vec<Atom>, &'a BTreeMap<Arc<str>, SlotTree>)> },
}

fn format_atom(atom: &Atom) -> String {
    match atom {
        Atom::Num(n) => n.to_string(),
        Atom::Bool(b) => if *b { "TRUE" } else { "FALSE" }.to_owned(),
        Atom::Str(s) => format!("\"{s}\""),
        Atom::Model(m) => m.as_ref().to_owned(),
    }
}

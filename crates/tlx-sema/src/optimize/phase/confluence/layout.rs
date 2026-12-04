//! Slot layout, action read/write descriptors, and inductive finite-set
//! classification for well-founded tau-confluence analysis.

use std::collections::{BTreeMap, BTreeSet};

use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::{visit, Program};

use super::super::domain::{atoms_mutually_comparable, Atom, Domain};
use super::super::{
    actions_preserve_slot_prop, detect_nat_counter_vars, eval_const_atom, eval_const_exact_set, is_inductively_nonneg, unwrap_tlc_eval,
    variable, Branch, BranchBindings, EvalCtx,
};

pub(super) const MAX_MAP_KEYS: usize = 32;
pub(super) const MAX_PHASES: usize = 32;
pub(super) const MAX_TOTAL_SLOTS: usize = 96;

#[derive(Clone, Debug)]
pub(super) struct NormalizedAction {
    pub name: String,
    pub expr: Expr,
    pub aliases: BTreeMap<LocalId, Atom>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum SlotRef {
    Phase(usize),
    Data(usize),
    Nat(usize),
    Set(usize),
}

#[derive(Clone, Debug)]
pub(super) enum VarSlots {
    Scalar(SlotRef),
    Map(BTreeMap<Atom, SlotRef>),
}

impl VarSlots {
    pub(super) fn all_slots(&self) -> Vec<SlotRef> {
        match self {
            Self::Scalar(s) => vec![*s],
            Self::Map(m) => m.values().copied().collect(),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct SlotLayout {
    pub(super) var_slots: Vec<VarSlots>,
    pub phase_domains: Vec<Vec<Atom>>,
    pub phase_count: usize,
    pub data_count: usize,
    pub nat_count: usize,
    pub set_count: usize,
    /// Optional proven finite element universe for each `Set` slot (used to
    /// establish `ToBound(|U|)` on `pending \cup {x}` and total `a \in set` guards).
    pub set_elem_atoms: Vec<Option<BTreeSet<Atom>>>,
}

impl SlotLayout {
    pub fn phase_slot_count(&self) -> usize {
        self.phase_domains.len()
    }

    pub(super) fn all_slots_of(&self, v: VarId) -> Vec<SlotRef> {
        self.var_slots[v.idx()].all_slots()
    }

    pub(super) fn atom_index(&self, p: usize, atom: &Atom) -> Option<usize> {
        self.phase_domains[p].iter().position(|a| a == atom)
    }
}

#[derive(Clone, Debug)]
pub(super) enum PhaseExpr {
    Const(usize),
    Ite { cond_id: usize, yes: Box<PhaseExpr>, no: Box<PhaseExpr> },
}

impl PhaseExpr {
    pub(super) fn collect_targets(&self, out: &mut BTreeSet<usize>) {
        match self {
            Self::Const(ph) => {
                out.insert(*ph);
            }
            Self::Ite { yes, no, .. } => {
                yes.collect_targets(out);
                no.collect_targets(out);
            }
        }
    }

    pub(super) fn all_targets(&self, f: &impl Fn(usize) -> bool) -> bool {
        match self {
            Self::Const(ph) => f(*ph),
            Self::Ite { yes, no, .. } => yes.all_targets(f) && no.all_targets(f),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum NatMeasureKind {
    None,
    Direct,
    ToBound(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TauNatOp {
    Keep,
    Dec(u32),
    Inc(u32),
    SetConst(u32),
    Other,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TauSetOp {
    Keep,
    Erase,
    Clear,
    Insert,
    ConstCard(u32),
    Other,
}

/// Leading interval guard `[lo, hi)` on a `Nat` slot or finite-set cardinality
/// (`hi = None` means unbounded above). Mirrors `NatRange` in `ConfluenceCertificate.lean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct NatRange {
    pub lo: u32,
    pub hi: Option<u32>,
}

impl NatRange {
    pub(super) const ANY: Self = Self { lo: 0, hi: None };

    pub(super) fn is_constrained(self) -> bool {
        self.lo > 0 || self.hi.is_some()
    }

    pub(super) fn eq(v: u32) -> Option<Self> {
        Some(Self { lo: v, hi: v.checked_add(1) })
    }

    pub(super) fn ge(lo: u32) -> Self {
        Self { lo, hi: None }
    }

    pub(super) fn lt(hi: u32) -> Self {
        Self { lo: 0, hi: Some(hi) }
    }

    pub(super) fn intersect(self, other: Self) -> Self {
        let lo = self.lo.max(other.lo);
        let hi = match (self.hi, other.hi) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        };
        Self { lo, hi }
    }

    pub(super) fn union(self, other: Self) -> Self {
        let lo = self.lo.min(other.lo);
        let hi = match (self.hi, other.hi) {
            (Some(a), Some(b)) => Some(a.max(b)),
            _ => None,
        };
        Self { lo, hi }
    }

    pub(super) fn mutex(self, other: Self) -> bool {
        self.hi.is_some_and(|b1| b1 <= other.lo) || other.hi.is_some_and(|b2| b2 <= self.lo)
    }
}

#[derive(Clone, Debug)]
pub(super) struct ActionRw {
    pub reads_phase: Vec<bool>,
    pub writes_phase: Vec<bool>,
    pub reads_data: Vec<bool>,
    pub writes_data: Vec<bool>,
    pub reads_nat: Vec<bool>,
    pub writes_nat: Vec<bool>,
    pub reads_set: Vec<bool>,
    pub writes_set: Vec<bool>,
    pub guard_phase: Vec<Option<usize>>,
    pub guard_nat: Vec<NatRange>,
    pub guard_set: Vec<NatRange>,
}

impl ActionRw {
    pub(super) fn empty(layout: &SlotLayout) -> Self {
        Self {
            reads_phase: vec![false; layout.phase_slot_count()],
            writes_phase: vec![false; layout.phase_slot_count()],
            reads_data: vec![false; layout.data_count],
            writes_data: vec![false; layout.data_count],
            reads_nat: vec![false; layout.nat_count],
            writes_nat: vec![false; layout.nat_count],
            reads_set: vec![false; layout.set_count],
            writes_set: vec![false; layout.set_count],
            guard_phase: vec![None; layout.phase_slot_count()],
            guard_nat: vec![NatRange::ANY; layout.nat_count],
            guard_set: vec![NatRange::ANY; layout.set_count],
        }
    }

    pub(super) fn mark_read(&mut self, slot: SlotRef) {
        match slot {
            SlotRef::Phase(i) => self.reads_phase[i] = true,
            SlotRef::Data(j) => self.reads_data[j] = true,
            SlotRef::Nat(k) => self.reads_nat[k] = true,
            SlotRef::Set(c) => self.reads_set[c] = true,
        }
    }

    pub(super) fn mark_write(&mut self, slot: SlotRef) {
        match slot {
            SlotRef::Phase(i) => self.writes_phase[i] = true,
            SlotRef::Data(j) => self.writes_data[j] = true,
            SlotRef::Nat(k) => self.writes_nat[k] = true,
            SlotRef::Set(c) => self.writes_set[c] = true,
        }
    }

    pub(super) fn mark_all_read(&mut self, layout: &SlotLayout, v: VarId) {
        for s in layout.all_slots_of(v) {
            self.mark_read(s);
        }
    }

    pub(super) fn mark_all_write(&mut self, layout: &SlotLayout, v: VarId) {
        for s in layout.all_slots_of(v) {
            self.mark_write(s);
        }
    }
}

pub(super) fn build_slot_layout(
    program: &Program,
    ctx: EvalCtx<'_>,
    init_branches: &[Branch],
    actions: &[NormalizedAction],
) -> Option<SlotLayout> {
    let mut raw_entries: Vec<(VarId, Option<Atom>, Domain)> = Vec::new();
    let mut var_is_map: Vec<Option<Vec<Atom>>> = Vec::with_capacity(program.vars.len());
    for (idx, dom) in ctx.domains.vars.iter().enumerate() {
        let vid = VarId(idx as u32);
        match dom {
            Domain::Function(keys, range)
                if !keys.is_empty()
                    && keys.len() <= MAX_MAP_KEYS
                    && atoms_mutually_comparable(keys)
                    && raw_entries.len() + keys.len() <= MAX_TOTAL_SLOTS =>
            {
                let ks: Vec<Atom> = keys.iter().cloned().collect();
                for k in &ks {
                    raw_entries.push((vid, Some(k.clone()), (**range).clone()));
                }
                var_is_map.push(Some(ks));
            }
            _ => {
                if raw_entries.len() + 1 > MAX_TOTAL_SLOTS {
                    return None;
                }
                raw_entries.push((vid, None, dom.clone()));
                var_is_map.push(None);
            }
        }
    }

    let nat_counter_vars = detect_nat_counter_vars(ctx, actions.iter().map(|a| (&a.expr, &a.aliases)));
    let set_measure_vars = detect_set_measure_vars(ctx, actions);

    let mut phase_domains: Vec<Vec<Atom>> = Vec::new();
    let mut data_count = 0usize;
    let mut nat_count = 0usize;
    let mut set_count = 0usize;
    let mut set_elem_atoms: Vec<Option<BTreeSet<Atom>>> = Vec::new();
    let mut slot_refs: Vec<SlotRef> = Vec::with_capacity(raw_entries.len());

    for (vid, key, dom) in &raw_entries {
        let is_small_atoms =
            matches!(dom, Domain::Atoms(atoms) if !atoms.is_empty() && atoms.len() <= MAX_PHASES && atoms_mutually_comparable(atoms));
        let is_nonneg_int = dom.is_nonneg_int()
            || (dom.integer_min().is_some()
                && nat_counter_vars.contains(vid)
                && is_inductively_nonneg(ctx, init_branches, actions.iter().map(|a| (&a.expr, &a.aliases)), *vid, key.as_ref()));
        if is_nonneg_int && (!is_small_atoms || nat_counter_vars.contains(vid)) {
            let id = nat_count;
            nat_count += 1;
            slot_refs.push(SlotRef::Nat(id));
        } else if let Domain::Set(elem_dom) = dom {
            if set_measure_vars.contains(vid) && is_inductively_finite_set(ctx, init_branches, actions, *vid, key.as_ref()) {
                let id = set_count;
                set_count += 1;
                let univ = match &**elem_dom {
                    Domain::Atoms(atoms) if atoms_mutually_comparable(atoms) => Some(atoms.clone()),
                    _ => None,
                };
                set_elem_atoms.push(univ);
                slot_refs.push(SlotRef::Set(id));
            } else {
                let id = data_count;
                data_count += 1;
                slot_refs.push(SlotRef::Data(id));
            }
        } else if let Domain::Atoms(atoms) = dom {
            if !atoms.is_empty() && atoms.len() <= MAX_PHASES && atoms_mutually_comparable(atoms) {
                let id = phase_domains.len();
                phase_domains.push(atoms.iter().cloned().collect());
                slot_refs.push(SlotRef::Phase(id));
            } else {
                let id = data_count;
                data_count += 1;
                slot_refs.push(SlotRef::Data(id));
            }
        } else {
            let id = data_count;
            data_count += 1;
            slot_refs.push(SlotRef::Data(id));
        }
    }

    let mut var_slots = Vec::with_capacity(program.vars.len());
    let mut cursor = 0usize;
    for keys in var_is_map {
        match keys {
            Some(ks) => {
                let mut map = BTreeMap::new();
                for k in ks {
                    map.insert(k, slot_refs[cursor]);
                    cursor += 1;
                }
                var_slots.push(VarSlots::Map(map));
            }
            None => {
                var_slots.push(VarSlots::Scalar(slot_refs[cursor]));
                cursor += 1;
            }
        }
    }

    let phase_count = phase_domains.iter().map(Vec::len).max().unwrap_or(1);
    Some(SlotLayout { var_slots, phase_domains, phase_count, data_count, nat_count, set_count, set_elem_atoms })
}

// =========================================================================
// Inductive Finite-Set Classification (Strictly from Init + Next)
// =========================================================================

fn detect_set_measure_vars(ctx: EvalCtx<'_>, actions: &[NormalizedAction]) -> BTreeSet<VarId> {
    let mut out = BTreeSet::new();
    for act in actions {
        scan_set_updates(ctx, &act.expr, &act.aliases, &mut out, 0);
    }
    out
}

fn scan_set_updates(ctx: EvalCtx<'_>, e: &Expr, aliases: &BTreeMap<LocalId, Atom>, out: &mut BTreeSet<VarId>, depth: usize) {
    if depth >= 64 {
        return;
    }
    if let ExprKind::Builtin { op: B::Eq, args } = &*e.kind {
        if args.len() == 2 {
            for (lhs, rhs) in [(&args[0], &args[1]), (&args[1], &args[0])] {
                if let Some(v) = variable(lhs, true) {
                    let rhs = unwrap_tlc_eval(rhs);
                    if is_set_measure_rhs(rhs) {
                        out.insert(v);
                    } else if let ExprKind::Except { base, updates } = &*rhs.kind {
                        if matches!(&*unwrap_tlc_eval(base).kind, ExprKind::Var(bv) if *bv == v) {
                            for (path, val) in updates {
                                if let [ExceptKey::Index(ixs)] = path.as_slice() {
                                    if ixs.len() == 1 && eval_const_atom(ctx, &ixs[0], aliases).is_some() && is_set_measure_rhs(val) {
                                        out.insert(v);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    visit::children(e, &mut |c| scan_set_updates(ctx, c, aliases, out, depth + 1));
}

fn is_set_measure_rhs(rhs: &Expr) -> bool {
    let rhs = unwrap_tlc_eval(rhs);
    match &*rhs.kind {
        ExprKind::SetEnum(es) => es.is_empty(),
        ExprKind::Builtin { op: B::SetMinus | B::Cup, args } if args.len() == 2 => true,
        _ => false,
    }
}

/// Proves inductively from `Init` and `Next` (never assuming invariants) that
/// slot `(vid, key)` always holds a finite set in every reachable state.
fn is_inductively_finite_set(
    ctx: EvalCtx<'_>,
    init_branches: &[Branch],
    actions: &[NormalizedAction],
    vid: VarId,
    key: Option<&Atom>,
) -> bool {
    init_establishes_finite_set(ctx, init_branches, vid, key)
        && actions_preserve_slot_prop(
            ctx,
            actions.iter().map(|a| (&a.expr, &a.aliases)),
            vid,
            key,
            |rhs, _, aliases| expr_is_finite_set(ctx, rhs, Some(vid), key, aliases, 0),
            |rhs, _, aliases| {
                matches!(&*rhs.kind, ExprKind::FnConstruct { body, .. }
                    if expr_is_finite_set(ctx, body, Some(vid), key, aliases, 0))
            },
        )
}

fn init_establishes_finite_set(ctx: EvalCtx<'_>, init_branches: &[Branch], vid: VarId, key: Option<&Atom>) -> bool {
    if init_branches.is_empty() {
        return false;
    }
    let empty_aliases = BTreeMap::new();
    for b in init_branches {
        let binds = BranchBindings::new(b, false);
        let ok = if let Some(rhs) = binds.get_or_reversed(vid) {
            init_rhs_is_finite_set(ctx, &rhs, key.is_some(), &empty_aliases)
        } else {
            b.terms.iter().any(|t| init_membership_is_finite_set(ctx, t, vid, key.is_some(), &empty_aliases))
        };
        if !ok {
            return false;
        }
    }
    true
}

fn init_rhs_is_finite_set(ctx: EvalCtx<'_>, rhs: &Expr, is_map: bool, aliases: &BTreeMap<LocalId, Atom>) -> bool {
    let rhs = unwrap_tlc_eval(rhs);
    if is_map {
        match &*rhs.kind {
            ExprKind::FnConstruct { body, .. } => expr_is_finite_set(ctx, body, None, None, aliases, 0),
            _ => false,
        }
    } else {
        expr_is_finite_set(ctx, rhs, None, None, aliases, 0)
    }
}

fn init_membership_is_finite_set(ctx: EvalCtx<'_>, term: &Expr, vid: VarId, is_map: bool, aliases: &BTreeMap<LocalId, Atom>) -> bool {
    let ExprKind::Builtin { op: B::In, args } = &*unwrap_tlc_eval(term).kind else {
        return false;
    };
    if args.len() != 2 || variable(&args[0], false) != Some(vid) {
        return false;
    }
    let set = unwrap_tlc_eval(&args[1]);
    let range_is_subsets_of_finite = |s: &Expr| match &*unwrap_tlc_eval(s).kind {
        ExprKind::Builtin { op: B::Subset, args } if args.len() == 1 => expr_is_finite_set(ctx, &args[0], None, None, aliases, 0),
        ExprKind::SetEnum(es) => es.iter().all(|e| expr_is_finite_set(ctx, e, None, None, aliases, 0)),
        _ => false,
    };
    if is_map {
        matches!(&*set.kind, ExprKind::FnSet { range, .. } if range_is_subsets_of_finite(range))
    } else {
        range_is_subsets_of_finite(set)
    }
}

/// Conservative check that `e` always evaluates to a finite set (assuming
/// `(ind_vid, ind_key)` is inductively finite when `Some`).
pub(super) fn expr_is_finite_set(
    ctx: EvalCtx<'_>,
    e: &Expr,
    ind_vid: Option<VarId>,
    ind_key: Option<&Atom>,
    aliases: &BTreeMap<LocalId, Atom>,
    depth: usize,
) -> bool {
    if depth >= 32 {
        return false;
    }
    let e = unwrap_tlc_eval(e);
    if let Some(vid) = ind_vid {
        if super::super::const_eval::matches_slot_expr(ctx, e, vid, ind_key, aliases) {
            return true;
        }
    }
    if eval_const_exact_set(ctx, e, aliases).is_some() {
        return true;
    }
    match &*e.kind {
        ExprKind::SetEnum(_) => true,
        ExprKind::Builtin { op: B::DotDot, args } if args.len() == 2 => true,
        ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => {
            expr_is_finite_set(ctx, &args[0], ind_vid, ind_key, aliases, depth + 1)
        }
        ExprKind::Builtin { op: B::Cap, args } if args.len() == 2 => {
            expr_is_finite_set(ctx, &args[0], ind_vid, ind_key, aliases, depth + 1)
                || expr_is_finite_set(ctx, &args[1], ind_vid, ind_key, aliases, depth + 1)
        }
        ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
            expr_is_finite_set(ctx, &args[0], ind_vid, ind_key, aliases, depth + 1)
                && expr_is_finite_set(ctx, &args[1], ind_vid, ind_key, aliases, depth + 1)
        }
        ExprKind::Builtin { op: B::Subset, args } if args.len() == 1 => {
            expr_is_finite_set(ctx, &args[0], ind_vid, ind_key, aliases, depth + 1)
        }
        ExprKind::SetFilter { bound, .. } => expr_is_finite_set(ctx, &bound.set, ind_vid, ind_key, aliases, depth + 1),
        ExprKind::SetMap { bounds, .. } => bounds.iter().all(|b| expr_is_finite_set(ctx, &b.set, ind_vid, ind_key, aliases, depth + 1)),
        ExprKind::If { then, els, .. } => {
            expr_is_finite_set(ctx, then, ind_vid, ind_key, aliases, depth + 1)
                && expr_is_finite_set(ctx, els, ind_vid, ind_key, aliases, depth + 1)
        }
        _ => false,
    }
}

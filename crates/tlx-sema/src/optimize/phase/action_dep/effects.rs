//! Algebraic semilattice [`SlotEffect`] summaries and conservative
//! multi-dimensional HIR read/write footprint extraction.
//!
//! Every unresolved index, dynamic key, partial `EXCEPT` path, primed RHS read,
//! or work-budget exhaustion fails closed by marking all affected leaf slots as
//! both read and [`SlotEffect::OpaqueWrite`].

use std::collections::{BTreeMap, BTreeSet};

use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::{visit, Program};

use super::super::domain::Atom;
use super::super::{
    collect_unchanged_vars, eval_const_exact_set, mentions_prime_or_unchanged, ordinary_unchanged, split_aliased_branches, unwrap_tlc_eval,
    variable, EvalCtx,
};
use super::guards::{extract_leading_guards, guards_mutually_exclusive, GuardAtom};
use super::monotone::{classify_leaf_rhs, collect_branch_guards, GuardFact, LeafTarget};
use super::slots::{peel_projection_spine, ProjStep, SlotLayout, SlotRef, SlotTree};

/// Cumulative HIR node budget for conservative read extraction (`CODE-15`).
pub(in crate::optimize::phase) const MAX_READ_WORK: usize = 4096;

/// Bounded semilattice effect summary for one `(action, leaf_slot)` pair.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum SlotEffect {
    /// Slot is provably unchanged (`UNCHANGED v` or `v' = v`).
    Unchanged,
    /// Verified non-overflowing constant integer delta `slot' = slot + d` with
    /// `d in min_delta..=max_delta` across all disjunctive branches.
    NatDelta { min_delta: i32, max_delta: i32 },
    /// Verified monotone non-decreasing integer update `slot' >= slot` without
    /// a fixed constant upper delta (e.g., guarded `m.term > slot` or `slot + e`
    /// with `e >= 0`).
    NatMonotone,
    /// Monotone set-union update `slot' = slot \cup rhs` where `rhs` is proved
    /// set-valued; `added_record_type_tags` is `Some(tags)` when every added
    /// element is a record with constant `type` field in `tags`, or `None` when
    /// unconstrained.
    SetUnion { added_record_type_tags: Option<BTreeSet<Atom>> },
    /// Monotone function/bag domain-growing update (`DOMAIN slot \subseteq DOMAIN slot'`,
    /// e.g. `v @@ g`, `[x \in DOMAIN v \cup S |-> ...]`, `[v EXCEPT ...]`, or `v (+) b`).
    /// `may_grow` is `true` for domain-extending ops (`@@`, `DOMAIN v \cup S`, `BagCup`,
    /// `BagUnion`) and `false` for domain-preserving `EXCEPT` updates.
    FuncDomGrow { may_grow: bool },
    /// Deterministic full replacement `slot' = rhs` not reading primed variables.
    Assign,
    /// Nondeterministic (`v' \in S`), partial/dynamic, or unrecognized write.
    OpaqueWrite,
}

impl SlotEffect {
    /// Whether this effect may modify the leaf slot.
    pub(in crate::optimize::phase) fn is_write(&self) -> bool {
        !matches!(self, Self::Unchanged)
    }

    /// Whether this effect is guaranteed monotone non-decreasing on its slot
    /// (`Unchanged`, `NatDelta` with `min_delta >= 0`, `NatMonotone`, `SetUnion`,
    /// or `FuncDomGrow`).
    pub(in crate::optimize::phase) fn is_monotone_non_decreasing(&self) -> bool {
        match self {
            Self::Unchanged | Self::NatMonotone | Self::SetUnion { .. } | Self::FuncDomGrow { .. } => true,
            Self::NatDelta { min_delta, .. } => *min_delta >= 0,
            Self::Assign | Self::OpaqueWrite => false,
        }
    }

    /// Sound upper bound across two disjunctive branches in the effect lattice.
    ///
    /// Note that `Unchanged` represents zero change (`delta = 0`, added set `{}`),
    /// so `Unchanged ⊔ NatDelta { lo, hi } = NatDelta { lo.min(0), hi.max(0) }`,
    /// preserving soundness for both monotone (`min_delta >= 0`) and strict
    /// (`min_delta > 0`) progress queries.
    pub(in crate::optimize::phase) fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Unchanged, Self::Unchanged) => Self::Unchanged,
            (Self::Unchanged, Self::NatDelta { min_delta, max_delta }) | (Self::NatDelta { min_delta, max_delta }, Self::Unchanged) => {
                Self::NatDelta { min_delta: (*min_delta).min(0), max_delta: (*max_delta).max(0) }
            }
            (Self::Unchanged, Self::NatMonotone) | (Self::NatMonotone, Self::Unchanged) | (Self::NatMonotone, Self::NatMonotone) => {
                Self::NatMonotone
            }
            (Self::NatDelta { min_delta, .. }, Self::NatMonotone) | (Self::NatMonotone, Self::NatDelta { min_delta, .. })
                if *min_delta >= 0 =>
            {
                Self::NatMonotone
            }
            (Self::Unchanged, Self::SetUnion { added_record_type_tags }) | (Self::SetUnion { added_record_type_tags }, Self::Unchanged) => {
                Self::SetUnion { added_record_type_tags: added_record_type_tags.clone() }
            }
            (Self::Unchanged, Self::FuncDomGrow { may_grow }) | (Self::FuncDomGrow { may_grow }, Self::Unchanged) => {
                Self::FuncDomGrow { may_grow: *may_grow }
            }
            (Self::FuncDomGrow { may_grow: a }, Self::FuncDomGrow { may_grow: b }) => Self::FuncDomGrow { may_grow: *a || *b },
            (Self::Unchanged, Self::Assign) | (Self::Assign, Self::Unchanged) => Self::Assign,
            (Self::OpaqueWrite, _) | (_, Self::OpaqueWrite) => Self::OpaqueWrite,
            (Self::NatDelta { min_delta: a_min, max_delta: a_max }, Self::NatDelta { min_delta: b_min, max_delta: b_max }) => {
                Self::NatDelta { min_delta: (*a_min).min(*b_min), max_delta: (*a_max).max(*b_max) }
            }
            (Self::SetUnion { added_record_type_tags: a }, Self::SetUnion { added_record_type_tags: b }) => {
                let tags = match (a, b) {
                    (Some(ta), Some(tb)) => Some(ta.union(tb).cloned().collect()),
                    _ => None,
                };
                Self::SetUnion { added_record_type_tags: tags }
            }
            (Self::Assign, Self::Assign) => Self::Assign,
            _ => Self::OpaqueWrite,
        }
    }
}

/// Complete read, algebraic write-effect, and leading-guard summary of one
/// ground `Next` action over a [`SlotLayout`].
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct ActionFootprint {
    pub reads_phase: Vec<bool>,
    pub reads_data: Vec<bool>,
    pub reads_nat: Vec<bool>,
    pub reads_set: Vec<bool>,
    pub phase_effects: Vec<SlotEffect>,
    pub data_effects: Vec<SlotEffect>,
    pub nat_effects: Vec<SlotEffect>,
    pub set_effects: Vec<SlotEffect>,
    pub guards: Vec<GuardAtom>,
}

impl ActionFootprint {
    pub(in crate::optimize::phase) fn empty(layout: &SlotLayout) -> Self {
        Self {
            reads_phase: vec![false; layout.phase_slot_count()],
            reads_data: vec![false; layout.data_count],
            reads_nat: vec![false; layout.nat_count],
            reads_set: vec![false; layout.set_count],
            phase_effects: vec![SlotEffect::Unchanged; layout.phase_slot_count()],
            data_effects: vec![SlotEffect::Unchanged; layout.data_count],
            nat_effects: vec![SlotEffect::Unchanged; layout.nat_count],
            set_effects: vec![SlotEffect::Unchanged; layout.set_count],
            guards: Vec::new(),
        }
    }

    pub(in crate::optimize::phase) fn mark_read(&mut self, slot: SlotRef) {
        match slot {
            SlotRef::Phase(i) => self.reads_phase[i] = true,
            SlotRef::Data(j) => self.reads_data[j] = true,
            SlotRef::Nat(k) => self.reads_nat[k] = true,
            SlotRef::Set(s) => self.reads_set[s] = true,
        }
    }

    pub(in crate::optimize::phase) fn mark_slots_read(&mut self, slots: &[SlotRef]) {
        for &s in slots {
            self.mark_read(s);
        }
    }

    pub(in crate::optimize::phase) fn mark_every_slot_read(&mut self) {
        self.reads_phase.fill(true);
        self.reads_data.fill(true);
        self.reads_nat.fill(true);
        self.reads_set.fill(true);
    }

    pub(in crate::optimize::phase) fn mark_every_slot_read_and_opaque_write(&mut self) {
        self.mark_every_slot_read();
        self.phase_effects.fill(SlotEffect::OpaqueWrite);
        self.data_effects.fill(SlotEffect::OpaqueWrite);
        self.nat_effects.fill(SlotEffect::OpaqueWrite);
        self.set_effects.fill(SlotEffect::OpaqueWrite);
    }

    #[allow(dead_code)] // Stage-2 footprint read query; exercised by `action_dep::tests`
    pub(in crate::optimize::phase) fn reads(&self, slot: SlotRef) -> bool {
        match slot {
            SlotRef::Phase(i) => self.reads_phase[i],
            SlotRef::Data(j) => self.reads_data[j],
            SlotRef::Nat(k) => self.reads_nat[k],
            SlotRef::Set(s) => self.reads_set[s],
        }
    }

    pub(in crate::optimize::phase) fn effect(&self, slot: SlotRef) -> &SlotEffect {
        match slot {
            SlotRef::Phase(i) => &self.phase_effects[i],
            SlotRef::Data(j) => &self.data_effects[j],
            SlotRef::Nat(k) => &self.nat_effects[k],
            SlotRef::Set(s) => &self.set_effects[s],
        }
    }

    pub(in crate::optimize::phase) fn set_effect(&mut self, slot: SlotRef, eff: SlotEffect) {
        match slot {
            SlotRef::Phase(i) => self.phase_effects[i] = eff,
            SlotRef::Data(j) => self.data_effects[j] = eff,
            SlotRef::Nat(k) => self.nat_effects[k] = eff,
            SlotRef::Set(s) => self.set_effects[s] = eff,
        }
    }

    #[allow(dead_code)] // Stage-2 footprint write query; exercised by `action_dep::tests`
    pub(in crate::optimize::phase) fn writes(&self, slot: SlotRef) -> bool {
        self.effect(slot).is_write()
    }

    pub(in crate::optimize::phase) fn writes_phase(&self, i: usize) -> bool {
        self.phase_effects[i].is_write()
    }

    pub(in crate::optimize::phase) fn writes_data(&self, j: usize) -> bool {
        self.data_effects[j].is_write()
    }

    pub(in crate::optimize::phase) fn writes_nat(&self, k: usize) -> bool {
        self.nat_effects[k].is_write()
    }

    #[allow(dead_code)] // Stage-2 set-slot write query; exercised by `action_dep::tests`
    pub(in crate::optimize::phase) fn writes_set(&self, s: usize) -> bool {
        self.set_effects[s].is_write()
    }

    /// First exact `PhaseEq` leading guard on phase slot `p`, if any.
    pub(in crate::optimize::phase) fn phase_eq_guard(&self, p: usize) -> Option<usize> {
        self.guards.iter().find_map(|g| match *g {
            GuardAtom::PhaseEq { slot, phase_idx } if slot == p => Some(phase_idx),
            _ => None,
        })
    }

    /// Whether `self` and `other` have conflicting exact `PhaseEq` guards on
    /// some phase slot (matching `ConfluenceCertificate.lean`'s `guardPhase`
    /// mutual-exclusion criterion).
    pub(in crate::optimize::phase) fn is_phase_eq_mutex(&self, other: &Self) -> bool {
        (0..self.reads_phase.len()).any(|p| matches!((self.phase_eq_guard(p), other.phase_eq_guard(p)), (Some(a), Some(b)) if a != b))
    }

    /// Whether `self` and `other` have mutually exclusive leading guards under
    /// the full [`GuardAtom`] algebra.
    #[allow(dead_code)] // Stage-2 POR/mover mutex query; exercised by `action_dep::tests`
    pub(in crate::optimize::phase) fn is_mutex(&self, other: &Self) -> bool {
        guards_mutually_exclusive(&self.guards, &other.guards)
    }

    /// Whether `self` and `other` have disjoint read/write and write/write
    /// footprints across every slot category.
    pub(in crate::optimize::phase) fn is_disjoint(&self, other: &Self) -> bool {
        let pair_disjoint = |tw: &[SlotEffect], tr: &[bool], aw: &[SlotEffect], ar: &[bool]| {
            tw.iter()
                .zip(tr.iter())
                .zip(aw.iter().zip(ar.iter()))
                .all(|((te, &tr), (ae, &ar))| !(te.is_write() && (ar || ae.is_write())) && !(ae.is_write() && tr))
        };
        pair_disjoint(&self.phase_effects, &self.reads_phase, &other.phase_effects, &other.reads_phase)
            && pair_disjoint(&self.data_effects, &self.reads_data, &other.data_effects, &other.reads_data)
            && pair_disjoint(&self.nat_effects, &self.reads_nat, &other.nat_effects, &other.reads_nat)
            && pair_disjoint(&self.set_effects, &self.reads_set, &other.set_effects, &other.reads_set)
    }
}

// =========================================================================
// Full Action Footprint Analysis
// =========================================================================

struct BranchState {
    var_has_frame: Vec<bool>,
    leaf_effects: BTreeMap<SlotRef, SlotEffect>,
    budget_exhausted: bool,
}

impl BranchState {
    fn new(var_count: usize) -> Self {
        Self { var_has_frame: vec![false; var_count], leaf_effects: BTreeMap::new(), budget_exhausted: false }
    }

    fn record_leaf_effect(&mut self, slot: SlotRef, eff: SlotEffect) {
        if !eff.is_write() {
            return;
        }
        match self.leaf_effects.get_mut(&slot) {
            None => {
                self.leaf_effects.insert(slot, eff);
            }
            Some(prev) => {
                // Multiple updates to the same leaf inside one branch widen
                // conservatively to `OpaqueWrite`.
                *prev = SlotEffect::OpaqueWrite;
            }
        }
    }

    fn record_subtree_opaque(&mut self, tree: &SlotTree, fp: &mut ActionFootprint) {
        let slots = tree.all_slots();
        fp.mark_slots_read(&slots);
        for s in slots {
            self.record_leaf_effect(s, SlotEffect::OpaqueWrite);
        }
    }
}

/// Analyze one ground action expression against `layout`, computing its
/// conservative read masks, per-slot [`SlotEffect`] lattice summaries, and
/// leading short-circuit-safe [`GuardAtom`]s.
pub(in crate::optimize::phase) fn analyze_action_footprint(
    program: &Program,
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    expr: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> ActionFootprint {
    let mut fp = ActionFootprint::empty(layout);
    let mut branches = Vec::new();
    if split_aliased_branches(expr, aliases, 0, &mut branches).is_none() || branches.is_empty() {
        // Conservative fail-closed fallback when branch splitting fails.
        record_expr_reads(ctx, layout, expr, aliases, &mut fp);
        for v in 0..program.vars.len() {
            for s in layout.all_slots_of(VarId(v as u32)) {
                fp.set_effect(s, SlotEffect::OpaqueWrite);
            }
        }
        attach_leading_guards(ctx, layout, expr, aliases, &mut fp);
        return fp;
    }

    let mut per_branch: Vec<BTreeMap<SlotRef, SlotEffect>> = Vec::with_capacity(branches.len());
    let mut read_budget = MAX_READ_WORK;
    let mut any_exhausted = false;
    for branch in &branches {
        let mut st = BranchState::new(program.vars.len());
        let branch_guards = collect_branch_guards(&branch.terms);
        for r in &branch.extra_reads {
            if !record_reads_for_policy(ctx, layout, r, &branch.aliases, None, &mut fp, &mut read_budget) {
                st.budget_exhausted = true;
            }
        }
        for term in &branch.terms {
            analyze_branch_term(ctx, layout, term, &branch.aliases, &branch_guards, &mut fp, &mut st, &mut read_budget);
        }
        if st.budget_exhausted {
            any_exhausted = true;
        }
        for (v_idx, &framed) in st.var_has_frame.iter().enumerate() {
            if !framed {
                // Unconstrained primed variable in TLA+ can change arbitrarily.
                for s in layout.all_slots_of(VarId(v_idx as u32)) {
                    st.leaf_effects.insert(s, SlotEffect::OpaqueWrite);
                }
            }
        }
        per_branch.push(st.leaf_effects);
    }

    if any_exhausted && layout.config.cumulative_read_budget {
        fp.mark_every_slot_read_and_opaque_write();
        attach_leading_guards(ctx, layout, expr, aliases, &mut fp);
        return fp;
    }

    // Join per-branch effects across all disjunctive branches and enforce the
    // multi-branch frame rule: any leaf written on one branch and left unchanged
    // on another branch must also be recorded as read.
    let all_slots = collect_all_layout_slots(layout);
    for slot in all_slots {
        let mut joined: Option<SlotEffect> = None;
        let mut saw_write = false;
        let mut saw_unchanged = false;
        for br_map in &per_branch {
            let eff = br_map.get(&slot).cloned().unwrap_or(SlotEffect::Unchanged);
            if eff.is_write() {
                saw_write = true;
            } else {
                saw_unchanged = true;
            }
            joined = Some(match joined {
                None => eff,
                Some(prev) => prev.join(&eff),
            });
        }
        if let Some(eff) = joined {
            fp.set_effect(slot, eff);
        }
        if per_branch.len() > 1 && saw_write && saw_unchanged {
            fp.mark_read(slot);
        }
    }

    attach_leading_guards(ctx, layout, expr, aliases, &mut fp);
    fp
}

fn attach_leading_guards(ctx: EvalCtx<'_>, layout: &SlotLayout, expr: &Expr, aliases: &BTreeMap<LocalId, Atom>, fp: &mut ActionFootprint) {
    let guards = extract_leading_guards(ctx, layout, expr, aliases);
    for g in &guards {
        fp.mark_read(g.slot());
    }
    fp.guards = guards;
}

fn collect_all_layout_slots(layout: &SlotLayout) -> Vec<SlotRef> {
    let mut out = Vec::with_capacity(layout.phase_slot_count() + layout.data_count + layout.nat_count + layout.set_count);
    for i in 0..layout.phase_slot_count() {
        out.push(SlotRef::Phase(i));
    }
    for j in 0..layout.data_count {
        out.push(SlotRef::Data(j));
    }
    for k in 0..layout.nat_count {
        out.push(SlotRef::Nat(k));
    }
    for s in 0..layout.set_count {
        out.push(SlotRef::Set(s));
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn analyze_branch_term<'a>(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    term: &'a Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    guards: &[GuardFact<'a>],
    fp: &mut ActionFootprint,
    st: &mut BranchState,
    read_budget: &mut usize,
) {
    let term = unwrap_tlc_eval(term);
    if let ExprKind::Builtin { op: B::Unchanged, args } = &*term.kind {
        if args.len() == 1 && ordinary_unchanged(&args[0]) {
            let mut vars = Vec::new();
            collect_unchanged_vars(&args[0], &mut vars);
            for v in vars {
                st.var_has_frame[v.idx()] = true;
            }
            return;
        }
    }
    if let ExprKind::Builtin { op: B::Eq, args } = &*term.kind {
        if args.len() == 2 {
            let target = match (variable(&args[0], true), variable(&args[1], true)) {
                (Some(v), None) => Some((v, &args[1])),
                (None, Some(v)) => Some((v, &args[0])),
                _ => None,
            };
            if let Some((v, rhs)) = target {
                let rhs = unwrap_tlc_eval(rhs);
                // `v' = v` is equivalent to `UNCHANGED v`.
                if matches!(&*rhs.kind, ExprKind::Var(rv) if *rv == v) {
                    st.var_has_frame[v.idx()] = true;
                    return;
                }
                // `v' = [v EXCEPT ...]` on any scalar, map, or record variable.
                if let ExprKind::Except { base, updates } = &*rhs.kind {
                    if matches!(&*unwrap_tlc_eval(base).kind, ExprKind::Var(bv) if *bv == v) {
                        st.var_has_frame[v.idx()] = true;
                        let root = &layout.var_slots[v.idx()];
                        if let SlotTree::Scalar(slot @ SlotRef::Data(_)) = root {
                            if !layout.config.mark_identity_except_as_write {
                                analyze_whole_var_data_except(ctx, layout, *slot, updates, aliases, fp, st, read_budget);
                                return;
                            }
                        }
                        analyze_except_updates(ctx, layout, v, root, updates, aliases, guards, fp, st, read_budget, 0);
                        return;
                    }
                }
                // General `v' = rhs`.
                if !record_reads_for_policy(ctx, layout, rhs, aliases, None, fp, read_budget) {
                    st.budget_exhausted = true;
                }
                st.var_has_frame[v.idx()] = true;
                classify_tree_rhs(ctx, layout, &layout.var_slots[v.idx()], rhs, aliases, guards, Some(v), st, 0);
                return;
            }
        }
    }
    // Any other term (guards, `v' \in S`, `v'[k] = ...`, etc.): record reads.
    if !record_reads_for_policy(ctx, layout, term, aliases, None, fp, read_budget) {
        st.budget_exhausted = true;
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_whole_var_data_except(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    slot: SlotRef,
    updates: &[(Vec<ExceptKey>, Expr)],
    aliases: &BTreeMap<LocalId, Atom>,
    fp: &mut ActionFootprint,
    st: &mut BranchState,
    read_budget: &mut usize,
) {
    fp.mark_read(slot);
    let mut has_prime = false;
    for (path, val) in updates {
        for pk in path {
            if let ExceptKey::Index(ixs) = pk {
                for ix in ixs {
                    if mentions_prime_or_unchanged(ix) {
                        has_prime = true;
                    }
                    if !record_reads_for_policy(ctx, layout, ix, aliases, None, fp, read_budget) {
                        st.budget_exhausted = true;
                    }
                }
            }
        }
        if mentions_prime_or_unchanged(val) {
            has_prime = true;
        }
        if !record_reads_for_policy(ctx, layout, val, aliases, Some(&[slot]), fp, read_budget) {
            st.budget_exhausted = true;
        }
    }
    let eff = if has_prime { SlotEffect::OpaqueWrite } else { SlotEffect::FuncDomGrow { may_grow: false } };
    st.record_leaf_effect(slot, eff);
}

#[allow(clippy::too_many_arguments)]
fn classify_tree_rhs<'a>(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    tree: &SlotTree,
    rhs: &'a Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    guards: &[GuardFact<'a>],
    whole_var: Option<VarId>,
    st: &mut BranchState,
    depth: usize,
) {
    let rhs = unwrap_tlc_eval(rhs);
    match tree {
        SlotTree::Scalar(slot) => {
            let eff =
                classify_leaf_rhs(ctx, layout, LeafTarget::Static { slot: *slot, allow_at: false, whole_var }, rhs, aliases, guards, 0);
            st.record_leaf_effect(*slot, eff);
        }
        SlotTree::Record(fields) if !layout.config.mark_identity_except_as_write && depth < 8 && !mentions_prime_or_unchanged(rhs) => {
            if let ExprKind::Record(rhs_fields) = &*rhs.kind {
                if rhs_fields.len() == fields.len() && rhs_fields.iter().all(|(k, _)| fields.contains_key(k)) {
                    for (fname, fval) in rhs_fields {
                        classify_tree_rhs(ctx, layout, &fields[fname], fval, aliases, guards, None, st, depth + 1);
                    }
                    return;
                }
            }
            for s in tree.all_slots() {
                st.record_leaf_effect(s, SlotEffect::Assign);
            }
        }
        SlotTree::Map(entries) if !layout.config.mark_identity_except_as_write && depth < 8 && !mentions_prime_or_unchanged(rhs) => {
            if let ExprKind::FnConstruct { bounds, body } = &*rhs.kind {
                if let [b] = bounds.as_slice() {
                    if let BoundVars::Many(ls) = &b.vars {
                        if ls.len() == 1 {
                            if let Some(dom_atoms) = eval_const_exact_set(ctx, &b.set, aliases) {
                                if dom_atoms.len() == entries.len() && dom_atoms.iter().all(|a| entries.contains_key(a)) {
                                    let lid = ls[0];
                                    for (k, child) in entries {
                                        let mut inner = aliases.clone();
                                        inner.insert(lid, k.clone());
                                        classify_tree_rhs(ctx, layout, child, body, &inner, guards, None, st, depth + 1);
                                    }
                                    return;
                                }
                            }
                        }
                    }
                }
            }
            for s in tree.all_slots() {
                st.record_leaf_effect(s, SlotEffect::Assign);
            }
        }
        _ => {
            let eff = if mentions_prime_or_unchanged(rhs) { SlotEffect::OpaqueWrite } else { SlotEffect::Assign };
            for s in tree.all_slots() {
                st.record_leaf_effect(s, eff.clone());
            }
        }
    }
}

enum ExceptPathResolution<'a> {
    ExactLeaf(SlotRef),
    PartialBeyondLeaf(SlotRef),
    Subtree(&'a SlotTree, usize),
}

fn resolve_except_path<'a>(
    ctx: EvalCtx<'_>,
    root: &'a SlotTree,
    path: &[ExceptKey],
    aliases: &BTreeMap<LocalId, Atom>,
) -> ExceptPathResolution<'a> {
    let steps: Vec<ProjStep<'_>> = path.iter().map(ProjStep::from_except_key).collect();
    let (node, consumed) = root.walk_prefix(ctx, &steps, aliases);
    match node {
        SlotTree::Scalar(s) if consumed == steps.len() => ExceptPathResolution::ExactLeaf(*s),
        SlotTree::Scalar(s) => ExceptPathResolution::PartialBeyondLeaf(*s),
        other => ExceptPathResolution::Subtree(other, consumed),
    }
}

/// Collect all leaf slots reachable from `node` by following `suffix` where
/// unresolved `Index` steps fan out across every key of a `SlotTree::Map`.
/// Returns `None` if any branch fails to reach a scalar leaf at the exact end
/// of `suffix` or if leaves mix incompatible slot categories.
fn collect_dynamic_except_leaves(
    ctx: EvalCtx<'_>,
    node: &SlotTree,
    suffix: &[ExceptKey],
    aliases: &BTreeMap<LocalId, Atom>,
    out: &mut Vec<SlotRef>,
) -> Option<()> {
    let Some((first, rest)) = suffix.split_first() else {
        return match node {
            SlotTree::Scalar(s) => {
                out.push(*s);
                Some(())
            }
            _ => None,
        };
    };
    match (node, first) {
        (SlotTree::Map(entries), ExceptKey::Index(ixs)) if ixs.len() == 1 => {
            if let Some(atom) = super::super::eval_const_atom(ctx, &ixs[0], aliases) {
                let child = entries.get(&atom)?;
                collect_dynamic_except_leaves(ctx, child, rest, aliases, out)
            } else {
                for child in entries.values() {
                    collect_dynamic_except_leaves(ctx, child, rest, aliases, out)?;
                }
                Some(())
            }
        }
        (SlotTree::Record(fields), ExceptKey::Field(f)) => {
            let child = fields.get(f)?;
            collect_dynamic_except_leaves(ctx, child, rest, aliases, out)
        }
        (SlotTree::Record(fields), ExceptKey::Index(ixs)) if ixs.len() == 1 => {
            let Some(Atom::Str(f)) = super::super::eval_const_atom(ctx, &ixs[0], aliases) else {
                return None;
            };
            let child = fields.get(&f)?;
            collect_dynamic_except_leaves(ctx, child, rest, aliases, out)
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)] // passes per-branch RW/effect accumulators and cumulative read budget directly
fn analyze_except_updates<'a>(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    v: VarId,
    root: &SlotTree,
    updates: &'a [(Vec<ExceptKey>, Expr)],
    aliases: &BTreeMap<LocalId, Atom>,
    guards: &[GuardFact<'a>],
    fp: &mut ActionFootprint,
    st: &mut BranchState,
    read_budget: &mut usize,
    depth: usize,
) {
    let mut seen_in_except: BTreeSet<SlotRef> = BTreeSet::new();
    for (path, val) in updates {
        // Always record reads from every index expression in the update path.
        for pk in path {
            if let ExceptKey::Index(ixs) = pk {
                for ix in ixs {
                    if !record_reads_for_policy(ctx, layout, ix, aliases, None, fp, read_budget) {
                        st.budget_exhausted = true;
                    }
                }
            }
        }
        match resolve_except_path(ctx, root, path, aliases) {
            ExceptPathResolution::ExactLeaf(slot) => {
                if !record_reads_for_policy(ctx, layout, val, aliases, Some(&[slot]), fp, read_budget) {
                    st.budget_exhausted = true;
                }
                let eff = if seen_in_except.insert(slot) {
                    let classified = classify_leaf_rhs(
                        ctx,
                        layout,
                        LeafTarget::Static { slot, allow_at: true, whole_var: None },
                        val,
                        aliases,
                        guards,
                        0,
                    );
                    if layout.config.mark_identity_except_as_write && !classified.is_write() {
                        SlotEffect::Assign
                    } else {
                        classified
                    }
                } else {
                    SlotEffect::OpaqueWrite
                };
                st.record_leaf_effect(slot, eff);
            }
            ExceptPathResolution::PartialBeyondLeaf(slot) => {
                fp.mark_read(slot);
                if !record_reads_for_policy(ctx, layout, val, aliases, Some(&[slot]), fp, read_budget) {
                    st.budget_exhausted = true;
                }
                seen_in_except.insert(slot);
                st.record_leaf_effect(slot, SlotEffect::OpaqueWrite);
            }
            ExceptPathResolution::Subtree(sub, consumed) => {
                let sub_slots = sub.all_slots();
                let val_u = unwrap_tlc_eval(val);
                // Nested `[sub EXCEPT ...]` where `base` is `@` (exact subtree hit).
                if consumed == path.len() && !layout.config.mark_identity_except_as_write && depth < 8 {
                    if let ExprKind::Except { base, updates: inner } = &*val_u.kind {
                        if matches!(&*unwrap_tlc_eval(base).kind, ExprKind::At) && sub_slots.iter().all(|s| !seen_in_except.contains(s)) {
                            for &s in &sub_slots {
                                seen_in_except.insert(s);
                            }
                            analyze_except_updates(ctx, layout, v, sub, inner, aliases, guards, fp, st, read_budget, depth + 1);
                            continue;
                        }
                    }
                    if let (SlotTree::Record(fields), ExprKind::Record(rhs_fields)) = (sub, &*val_u.kind) {
                        if rhs_fields.len() == fields.len()
                            && rhs_fields.iter().all(|(k, _)| fields.contains_key(k))
                            && !mentions_prime_or_unchanged(val_u)
                            && sub_slots.iter().all(|s| !seen_in_except.contains(s))
                        {
                            if !record_reads_for_policy(ctx, layout, val, aliases, Some(&sub_slots), fp, read_budget) {
                                st.budget_exhausted = true;
                            }
                            for &s in &sub_slots {
                                seen_in_except.insert(s);
                            }
                            classify_tree_rhs(ctx, layout, sub, val_u, aliases, guards, None, st, depth + 1);
                            continue;
                        }
                    }
                }
                if !record_reads_for_policy(ctx, layout, val, aliases, Some(&sub_slots), fp, read_budget) {
                    st.budget_exhausted = true;
                }
                // Dynamic map-key monotone `EXCEPT` (e.g. `[term EXCEPT ![dyn] = @ + 1]`
                // or `[durableState EXCEPT ![dyn].currentTerm = @ + 1]`): when every key
                // resolves `path[consumed..]` to a uniform leaf category and `val` is
                // monotone non-decreasing, join `Unchanged ⊔ eff` on only the matched leaves.
                if consumed < path.len() && !layout.config.mark_identity_except_as_write && depth == 0 {
                    let mut matched = Vec::new();
                    if collect_dynamic_except_leaves(ctx, sub, &path[consumed..], aliases, &mut matched).is_some()
                        && !matched.is_empty()
                        && matched.iter().all(|s| !seen_in_except.contains(s))
                    {
                        let all_set = matched.iter().all(|s| matches!(s, SlotRef::Set(_)));
                        let all_nat_or_data = matched.iter().all(|s| matches!(s, SlotRef::Nat(_) | SlotRef::Data(_)));
                        if all_set || all_nat_or_data {
                            let eff = classify_leaf_rhs(
                                ctx,
                                layout,
                                LeafTarget::Dynamic { var: v, path, is_set: all_set },
                                val,
                                aliases,
                                guards,
                                0,
                            );
                            if eff.is_monotone_non_decreasing() {
                                let joined = SlotEffect::Unchanged.join(&eff);
                                fp.mark_slots_read(&matched);
                                for &s in &matched {
                                    seen_in_except.insert(s);
                                    st.record_leaf_effect(s, joined.clone());
                                }
                                continue;
                            }
                        }
                    }
                }
                for &s in &sub_slots {
                    seen_in_except.insert(s);
                }
                st.record_subtree_opaque(sub, fp);
            }
        }
    }
}

// =========================================================================
// Conservative Read Extraction
// =========================================================================

/// Conservatively record every leaf slot that evaluating `e` may read.
/// Returns `true` when traversal completed within [`MAX_READ_WORK`], or `false`
/// when budget/depth exhaustion forced marking every slot read.
pub(in crate::optimize::phase) fn record_expr_reads(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    fp: &mut ActionFootprint,
) -> bool {
    let mut budget = MAX_READ_WORK;
    record_expr_reads_budgeted(ctx, layout, e, aliases, None, fp, &mut budget)
}

fn record_reads_for_policy(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    at_slots: Option<&[SlotRef]>,
    fp: &mut ActionFootprint,
    shared_budget: &mut usize,
) -> bool {
    if layout.config.cumulative_read_budget {
        record_expr_reads_budgeted(ctx, layout, e, aliases, at_slots, fp, shared_budget)
    } else {
        let mut local_budget = MAX_READ_WORK;
        record_expr_reads_budgeted(ctx, layout, e, aliases, at_slots, fp, &mut local_budget)
    }
}

fn record_expr_reads_budgeted(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    at_slots: Option<&[SlotRef]>,
    fp: &mut ActionFootprint,
    budget: &mut usize,
) -> bool {
    let mut exhausted = false;
    record_expr_reads_rec(ctx, layout, e, aliases, at_slots, fp, budget, 0, &mut exhausted);
    !exhausted
}

#[allow(clippy::too_many_arguments)] // recursive read walker carries shared budget and `@` scope directly
fn record_expr_reads_rec(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    at_slots: Option<&[SlotRef]>,
    fp: &mut ActionFootprint,
    budget: &mut usize,
    depth: usize,
    exhausted: &mut bool,
) {
    if depth >= 128 || *budget == 0 {
        *exhausted = true;
        fp.mark_every_slot_read();
        return;
    }
    *budget -= 1;
    match &*e.kind {
        ExprKind::Var(v) => {
            fp.mark_slots_read(&layout.all_slots_of(*v));
        }
        ExprKind::At => match at_slots {
            Some(slots) => fp.mark_slots_read(slots),
            None => fp.mark_every_slot_read(),
        },
        ExprKind::FnApp { .. } | ExprKind::Field { .. } => {
            if let Some((v, steps)) = peel_projection_spine(e, true) {
                let (node, consumed) = layout.var_slots[v.idx()].walk_prefix(ctx, &steps, aliases);
                fp.mark_slots_read(&node.all_slots());
                for rem in &steps[consumed..] {
                    if let ProjStep::Index(args) = rem {
                        for arg in *args {
                            record_expr_reads_rec(ctx, layout, arg, aliases, at_slots, fp, budget, depth + 1, exhausted);
                        }
                    }
                }
                return;
            }
            visit::children(e, &mut |c| record_expr_reads_rec(ctx, layout, c, aliases, at_slots, fp, budget, depth + 1, exhausted));
        }
        ExprKind::Except { base, updates } => {
            // `base` and path indices evaluate in the outer `@` scope; inner update
            // RHS `@` refers only to a sub-value of `base`, whose reads are already
            // recorded by visiting `base` above.
            record_expr_reads_rec(ctx, layout, base, aliases, at_slots, fp, budget, depth + 1, exhausted);
            for (path, val) in updates {
                for pk in path {
                    if let ExceptKey::Index(ixs) = pk {
                        for ix in ixs {
                            record_expr_reads_rec(ctx, layout, ix, aliases, at_slots, fp, budget, depth + 1, exhausted);
                        }
                    }
                }
                record_expr_reads_rec(ctx, layout, val, aliases, Some(&[]), fp, budget, depth + 1, exhausted);
            }
        }
        ExprKind::Quant { bounds, body, .. } | ExprKind::FnConstruct { bounds, body } => {
            let mut inner = aliases.clone();
            for b in bounds {
                record_expr_reads_rec(ctx, layout, &b.set, &inner, at_slots, fp, budget, depth + 1, exhausted);
                for &lid in b.vars.locals() {
                    inner.remove(&lid);
                }
            }
            record_expr_reads_rec(ctx, layout, body, &inner, at_slots, fp, budget, depth + 1, exhausted);
        }
        ExprKind::SetMap { expr, bounds } => {
            let mut inner = aliases.clone();
            for b in bounds {
                record_expr_reads_rec(ctx, layout, &b.set, &inner, at_slots, fp, budget, depth + 1, exhausted);
                for &lid in b.vars.locals() {
                    inner.remove(&lid);
                }
            }
            record_expr_reads_rec(ctx, layout, expr, &inner, at_slots, fp, budget, depth + 1, exhausted);
        }
        ExprKind::SetFilter { bound, pred } => {
            record_expr_reads_rec(ctx, layout, &bound.set, aliases, at_slots, fp, budget, depth + 1, exhausted);
            let mut inner = aliases.clone();
            for &lid in bound.vars.locals() {
                inner.remove(&lid);
            }
            record_expr_reads_rec(ctx, layout, pred, &inner, at_slots, fp, budget, depth + 1, exhausted);
        }
        ExprKind::Choose { vars, set, body } => {
            if let Some(s) = set {
                record_expr_reads_rec(ctx, layout, s, aliases, at_slots, fp, budget, depth + 1, exhausted);
            }
            let mut inner = aliases.clone();
            for &lid in vars.locals() {
                inner.remove(&lid);
            }
            record_expr_reads_rec(ctx, layout, body, &inner, at_slots, fp, budget, depth + 1, exhausted);
        }
        _ => {
            visit::children(e, &mut |c| record_expr_reads_rec(ctx, layout, c, aliases, at_slots, fp, budget, depth + 1, exhausted));
        }
    }
}

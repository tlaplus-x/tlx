//! Multi-dimensional fixed-domain slot trees and expression-to-slot resolution
//! shared across `optimize::phase` dependency, confluence, mover, POR, and
//! progress-measure passes.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::Program;

use super::super::domain::{atoms_mutually_comparable, Atom, Domain};
use super::super::equiv_sym::MovedKeys;
use super::super::{detect_nat_counter_vars, eval_const_atom, is_inductively_nonneg, unwrap_tlc_eval, Branch, EvalCtx, ScalarsetLayout};

/// Maximum recursive expansion depth for nested fixed-domain maps and records.
pub(in crate::optimize::phase) const MAX_SLOT_DEPTH: usize = 3;
/// Default total leaf-slot budget for general multi-dimensional layouts.
pub(in crate::optimize::phase) const MAX_TOTAL_SLOTS: usize = 256;
/// Maximum number of fixed keys per expanded map or record level.
pub(in crate::optimize::phase) const MAX_MAP_KEYS: usize = 32;
/// Maximum number of discrete values in a `Phase` leaf slot domain.
pub(in crate::optimize::phase) const MAX_PHASES: usize = 32;

// Pin that every phase index fits in `GuardAtom::PhaseIn::mask: u64` (`ARCH-07`).
const _: () = assert!(MAX_PHASES <= u64::BITS as usize);

/// Typed leaf slot identifier within a [`SlotLayout`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(in crate::optimize::phase) enum SlotRef {
    Phase(usize),
    Data(usize),
    Nat(usize),
    Set(usize),
}

/// One resolved structural step inside a variable's [`SlotTree`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::optimize::phase) enum SlotStep {
    Index(Atom),
    Field(Arc<str>),
}

/// Resolved variable and projection-step path locating one leaf [`SlotRef`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::optimize::phase) struct SlotPath {
    pub var: VarId,
    pub steps: Vec<SlotStep>,
}

/// Recursive fixed-domain slot decomposition of a single state variable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum SlotTree {
    Scalar(SlotRef),
    Map(BTreeMap<Atom, SlotTree>),
    Record(BTreeMap<Arc<str>, SlotTree>),
}

impl SlotTree {
    /// Collect all leaf [`SlotRef`]s in deterministic traversal order.
    pub(in crate::optimize::phase) fn all_slots(&self) -> Vec<SlotRef> {
        let mut out = Vec::new();
        self.collect_slots(&mut out);
        out
    }

    pub(in crate::optimize::phase) fn collect_slots(&self, out: &mut Vec<SlotRef>) {
        match self {
            Self::Scalar(s) => out.push(*s),
            Self::Map(m) => {
                for child in m.values() {
                    child.collect_slots(out);
                }
            }
            Self::Record(fs) => {
                for child in fs.values() {
                    child.collect_slots(out);
                }
            }
        }
    }

    /// Descend one resolved typed step (`Index(Atom)` or `Field(Arc<str>)`),
    /// treating string-indexed record access (`rec["f"]`) identically to `rec.f`.
    pub(super) fn child(&self, step: &SlotStep) -> Option<&Self> {
        match (self, step) {
            (Self::Map(m), SlotStep::Index(k)) => m.get(k),
            (Self::Record(fs), SlotStep::Field(f)) => fs.get(f),
            (Self::Record(fs), SlotStep::Index(Atom::Str(f))) => fs.get(f),
            _ => None,
        }
    }

    /// Walk the longest resolvable prefix of raw [`ProjStep`]s starting at
    /// `self`, returning `(deepest_node, consumed_step_count)`.
    pub(super) fn walk_prefix(&self, ctx: EvalCtx<'_>, steps: &[ProjStep<'_>], aliases: &BTreeMap<LocalId, Atom>) -> (&Self, usize) {
        let mut cur = self;
        for (idx, step) in steps.iter().enumerate() {
            let Some(resolved) = step.resolve(ctx, aliases) else {
                return (cur, idx);
            };
            let Some(next) = cur.child(&resolved) else {
                return (cur, idx);
            };
            cur = next;
        }
        (cur, steps.len())
    }

    /// Walk the longest resolvable prefix of `ExceptKey` steps starting at
    /// `self`, returning `(deepest_node, resolved_steps)`.
    ///
    /// `resolved_steps.len() == path.len()` indicates an exact path hit;
    /// `resolved_steps.len() < path.len()` indicates a partial prefix stopped
    /// at a leaf or unresolved/out-of-domain step.
    pub(in crate::optimize::phase) fn walk_except_prefix(
        &self,
        ctx: EvalCtx<'_>,
        path: &[ExceptKey],
        aliases: &BTreeMap<LocalId, Atom>,
    ) -> (&Self, Vec<SlotStep>) {
        let mut cur = self;
        let mut resolved_steps = Vec::with_capacity(path.len());
        for pk in path {
            let Some(resolved) = ProjStep::from_except_key(pk).resolve(ctx, aliases) else {
                break;
            };
            let Some(next) = cur.child(&resolved) else {
                break;
            };
            cur = next;
            resolved_steps.push(resolved);
        }
        (cur, resolved_steps)
    }
}

/// Outcome of resolving a state expression against a [`SlotLayout`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum SlotTarget<'a> {
    /// Expression resolved to a single leaf slot.
    Leaf(SlotRef),
    /// Expression resolved to an interior map/record subtree.
    Subtree(&'a SlotTree),
}

/// Raw expression projection step peeled from nested `FnApp`, `Field`, or
/// `ExceptKey` paths.
pub(super) enum ProjStep<'a> {
    Index(&'a [Expr]),
    Field(&'a Arc<str>),
}

impl<'a> ProjStep<'a> {
    fn from_except_key(key: &'a ExceptKey) -> Self {
        match key {
            ExceptKey::Index(ixs) => Self::Index(ixs),
            ExceptKey::Field(f) => Self::Field(f),
        }
    }

    fn resolve(&self, ctx: EvalCtx<'_>, aliases: &BTreeMap<LocalId, Atom>) -> Option<SlotStep> {
        match self {
            Self::Index(args) if args.len() == 1 => Some(SlotStep::Index(eval_const_atom(ctx, &args[0], aliases)?)),
            Self::Index(_) => None,
            Self::Field(f) => Some(SlotStep::Field((*f).clone())),
        }
    }
}

/// Peel nested `FnApp` and `Field` projections down to a root `Var(v)` (or
/// `Prime(Var(v))` when `allow_prime` is true), returning steps in outer-to-inner
/// application order (`v[k1][k2].f` -> `[Index([k1]), Index([k2]), Field("f")]`).
pub(super) fn peel_projection_spine<'a>(expr: &'a Expr, allow_prime: bool) -> Option<(VarId, Vec<ProjStep<'a>>)> {
    let mut rev_steps = Vec::new();
    let mut cur = unwrap_tlc_eval(expr);
    for _ in 0..64 {
        match &*cur.kind {
            ExprKind::Var(v) => {
                rev_steps.reverse();
                return Some((*v, rev_steps));
            }
            ExprKind::Builtin { op: B::Prime, args } if allow_prime && args.len() == 1 => {
                if let ExprKind::Var(v) = &*unwrap_tlc_eval(&args[0]).kind {
                    rev_steps.reverse();
                    return Some((*v, rev_steps));
                }
                return None;
            }
            ExprKind::FnApp { func, args } => {
                rev_steps.push(ProjStep::Index(args));
                cur = unwrap_tlc_eval(func);
            }
            ExprKind::Field { record, field } => {
                rev_steps.push(ProjStep::Field(field));
                cur = unwrap_tlc_eval(record);
            }
            _ => return None,
        }
    }
    None
}

/// Configuration controlling how [`SlotLayout::build`] expands and classifies
/// variable slots, and how `analyze_action_footprint` handles compatibility
/// policies between general multi-dimensional analysis and 1D confluence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) struct SlotLayoutConfig {
    pub max_depth: usize,
    pub max_map_keys: usize,
    pub max_phases: usize,
    pub max_total_slots: usize,
    pub expand_records: bool,
    pub classify_sets: bool,
}

impl SlotLayoutConfig {
    /// General multi-dimensional layout configuration supporting up to
    /// [`MAX_SLOT_DEPTH`] nested maps/records and `SlotRef::Set` leaves.
    pub(in crate::optimize::phase) const fn multi_dim() -> Self {
        Self {
            max_depth: MAX_SLOT_DEPTH,
            max_map_keys: MAX_MAP_KEYS,
            max_phases: MAX_PHASES,
            max_total_slots: MAX_TOTAL_SLOTS,
            expand_records: true,
            classify_sets: true,
        }
    }
}

/// Complete per-variable slot tree layout and leaf-category metadata.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct SlotLayout {
    pub var_slots: Vec<SlotTree>,
    pub phase_domains: Vec<Vec<Atom>>,
    pub set_domains: Vec<Domain>,
    pub phase_count: usize,
    pub data_count: usize,
    pub nat_count: usize,
    pub set_count: usize,
}

#[derive(Clone)]
enum RawTree {
    Leaf(Domain),
    Map(BTreeMap<Atom, RawTree>),
    Record(BTreeMap<Arc<str>, RawTree>),
}

impl RawTree {
    fn leaf_count(&self) -> usize {
        match self {
            Self::Leaf(_) => 1,
            Self::Map(m) => m.values().map(Self::leaf_count).sum(),
            Self::Record(fs) => fs.values().map(Self::leaf_count).sum(),
        }
    }
}

fn plan_raw_tree(dom: &Domain, depth: usize, cfg: &SlotLayoutConfig, budget: usize) -> RawTree {
    if depth >= cfg.max_depth || budget <= 1 {
        return RawTree::Leaf(dom.clone());
    }
    match dom {
        Domain::Function(keys, range) if !keys.is_empty() && keys.len() <= cfg.max_map_keys && atoms_mutually_comparable(keys) => {
            let n = keys.len();
            if n > budget {
                return RawTree::Leaf(dom.clone());
            }
            // Uniform expansion across all keys at this level.
            let per_key_budget = budget / n;
            let sample = plan_raw_tree(range, depth + 1, cfg, per_key_budget);
            let sample_leaves = sample.leaf_count();
            if n.saturating_mul(sample_leaves) <= budget {
                let mut entries = BTreeMap::new();
                for k in keys {
                    entries.insert(k.clone(), sample.clone());
                }
                RawTree::Map(entries)
            } else {
                let mut entries = BTreeMap::new();
                for k in keys {
                    entries.insert(k.clone(), RawTree::Leaf((**range).clone()));
                }
                RawTree::Map(entries)
            }
        }
        Domain::Record(fields) if cfg.expand_records && !fields.is_empty() && fields.len() <= cfg.max_map_keys => {
            let n = fields.len();
            if n > budget {
                return RawTree::Leaf(dom.clone());
            }
            let mut entries = BTreeMap::new();
            let mut used = 0usize;
            for (idx, (fname, fdom)) in fields.iter().enumerate() {
                let remaining_fields = n - idx - 1;
                let child_budget = budget.saturating_sub(used + remaining_fields).max(1);
                let child = plan_raw_tree(fdom, depth + 1, cfg, child_budget);
                used += child.leaf_count();
                entries.insert(fname.clone(), child);
            }
            if used <= budget {
                RawTree::Record(entries)
            } else {
                let shallow = fields.iter().map(|(k, d)| (k.clone(), RawTree::Leaf(d.clone()))).collect();
                RawTree::Record(shallow)
            }
        }
        _ => RawTree::Leaf(dom.clone()),
    }
}

fn atom_is_moved_key(atom: &Atom, moved: &MovedKeys) -> bool {
    match atom {
        Atom::Model(m) => moved.contains_model(m),
        Atom::Str(s) => moved.contains_str(s),
        // `SymGroupKind::Int` scalarset keys are position-typed via `ScalarsetLayout`
        // (never excluded by raw integer value, so numeric control phases `0/1/2`
        // overlapping `Proc = {0, 1, 2}` stay `Phase` slots at `Plain` positions).
        Atom::Num(_) | Atom::Bool(_) => false,
    }
}

fn leaf_scalarset_layout<'a>(root: &'a ScalarsetLayout, path: &[SlotStep]) -> Option<&'a ScalarsetLayout> {
    let mut cur = root;
    for step in path {
        cur = match (cur, step) {
            (ScalarsetLayout::Plain, _) => return Some(&ScalarsetLayout::Plain),
            (ScalarsetLayout::Func { range, .. }, SlotStep::Index(_)) => range.as_ref(),
            (ScalarsetLayout::Seq(elem), SlotStep::Index(_)) => elem.as_ref(),
            (ScalarsetLayout::Tuple(ts), SlotStep::Index(Atom::Num(n))) => {
                let idx = usize::try_from(*n).ok()?.checked_sub(1)?;
                ts.get(idx)?
            }
            (ScalarsetLayout::Record(fs), SlotStep::Field(f)) => fs.get(f)?,
            _ => return None,
        };
    }
    Some(cur)
}

struct LayoutBuilder<'a> {
    ctx: EvalCtx<'a>,
    init_branches: &'a [Branch],
    actions: &'a [(&'a Expr, &'a BTreeMap<LocalId, Atom>)],
    nat_counter_vars: BTreeSet<VarId>,
    avoid_phase_keys: Option<&'a MovedKeys>,
    var_layouts: Option<&'a [ScalarsetLayout]>,
    cfg: SlotLayoutConfig,
    phase_domains: Vec<Vec<Atom>>,
    set_domains: Vec<Domain>,
    data_count: usize,
    nat_count: usize,
}

impl<'a> LayoutBuilder<'a> {
    fn classify_leaf(&mut self, vid: VarId, path: &[SlotStep], dom: &Domain) -> SlotRef {
        let leaf_has_int_key = self
            .var_layouts
            .and_then(|ls| ls.get(vid.idx()))
            .and_then(|r| leaf_scalarset_layout(r, path))
            .is_some_and(ScalarsetLayout::has_int_key);
        let phase_atoms_ok = |atoms: &BTreeSet<Atom>| {
            !leaf_has_int_key
                && !atoms.is_empty()
                && atoms.len() <= self.cfg.max_phases
                && atoms_mutually_comparable(atoms)
                && self.avoid_phase_keys.is_none_or(|moved| atoms.iter().all(|a| !atom_is_moved_key(a, moved)))
        };
        let is_small_atoms = matches!(dom, Domain::Atoms(atoms) if phase_atoms_ok(atoms));
        let top_level_key = match path {
            [] => Some(None),
            [SlotStep::Index(k)] => Some(Some(k)),
            _ => None,
        };
        let is_nonneg_int = !leaf_has_int_key
            && (dom.is_nonneg_int()
                || (dom.integer_min().is_some()
                    && self.nat_counter_vars.contains(&vid)
                    && top_level_key
                        .is_some_and(|key| is_inductively_nonneg(self.ctx, self.init_branches, self.actions.iter().copied(), vid, key))));
        if is_nonneg_int && (!is_small_atoms || self.nat_counter_vars.contains(&vid)) {
            let id = self.nat_count;
            self.nat_count += 1;
            SlotRef::Nat(id)
        } else if let Domain::Atoms(atoms) = dom {
            if phase_atoms_ok(atoms) {
                let id = self.phase_domains.len();
                self.phase_domains.push(atoms.iter().cloned().collect());
                SlotRef::Phase(id)
            } else {
                let id = self.data_count;
                self.data_count += 1;
                SlotRef::Data(id)
            }
        } else if self.cfg.classify_sets && matches!(dom, Domain::Set(_)) {
            let id = self.set_domains.len();
            self.set_domains.push(dom.clone());
            SlotRef::Set(id)
        } else {
            let id = self.data_count;
            self.data_count += 1;
            SlotRef::Data(id)
        }
    }

    fn assign_tree(&mut self, vid: VarId, path: &mut Vec<SlotStep>, raw: RawTree) -> SlotTree {
        match raw {
            RawTree::Leaf(dom) => SlotTree::Scalar(self.classify_leaf(vid, path, &dom)),
            RawTree::Map(entries) => {
                let mut map = BTreeMap::new();
                for (k, child) in entries {
                    path.push(SlotStep::Index(k.clone()));
                    let sub = self.assign_tree(vid, path, child);
                    path.pop();
                    map.insert(k, sub);
                }
                SlotTree::Map(map)
            }
            RawTree::Record(entries) => {
                let mut rec = BTreeMap::new();
                for (f, child) in entries {
                    path.push(SlotStep::Field(f.clone()));
                    let sub = self.assign_tree(vid, path, child);
                    path.pop();
                    rec.insert(f, sub);
                }
                SlotTree::Record(rec)
            }
        }
    }
}

impl SlotLayout {
    /// Build a [`SlotLayout`] from inferred forward domains, `Init` branches,
    /// and ground `Next` actions under `cfg`.
    pub(in crate::optimize::phase) fn build<'a>(
        program: &Program,
        ctx: EvalCtx<'a>,
        init_branches: &[Branch],
        actions: &[(&'a Expr, &'a BTreeMap<LocalId, Atom>)],
        avoid_phase_keys: Option<&MovedKeys>,
        cfg: SlotLayoutConfig,
    ) -> Option<Self> {
        Self::build_with_var_layouts(program, ctx, init_branches, actions, avoid_phase_keys, None, cfg)
    }

    /// Like [`Self::build`], additionally using per-variable [`ScalarsetLayout`]
    /// position information to demote moved `SymGroupKind::Int` ID leaf slots to
    /// `Data` without suppressing overlapping numeric control phases at `Plain`
    /// positions.
    pub(in crate::optimize::phase) fn build_with_var_layouts<'a>(
        program: &Program,
        ctx: EvalCtx<'a>,
        init_branches: &[Branch],
        actions: &[(&'a Expr, &'a BTreeMap<LocalId, Atom>)],
        avoid_phase_keys: Option<&MovedKeys>,
        var_layouts: Option<&[ScalarsetLayout]>,
        cfg: SlotLayoutConfig,
    ) -> Option<Self> {
        let mut raw_trees = Vec::with_capacity(program.vars.len());
        let mut used_leaves = 0usize;
        for (idx, dom) in ctx.domains.vars.iter().enumerate() {
            let reserved = program.vars.len() - idx - 1;
            let budget = cfg.max_total_slots.checked_sub(used_leaves + reserved)?;
            if budget == 0 {
                return None;
            }
            let tree = plan_raw_tree(dom, 0, &cfg, budget);
            used_leaves += tree.leaf_count();
            raw_trees.push(tree);
        }

        let nat_counter_vars = detect_nat_counter_vars(ctx, actions.iter().copied());
        let mut builder = LayoutBuilder {
            ctx,
            init_branches,
            actions,
            nat_counter_vars,
            avoid_phase_keys,
            var_layouts,
            cfg,
            phase_domains: Vec::new(),
            set_domains: Vec::new(),
            data_count: 0,
            nat_count: 0,
        };
        let mut var_slots = Vec::with_capacity(program.vars.len());
        let mut path = Vec::new();
        for (idx, raw) in raw_trees.into_iter().enumerate() {
            let vid = VarId(idx as u32);
            var_slots.push(builder.assign_tree(vid, &mut path, raw));
        }
        let phase_count = builder.phase_domains.iter().map(Vec::len).max().unwrap_or(1);
        let set_count = builder.set_domains.len();
        Some(Self {
            var_slots,
            phase_domains: builder.phase_domains,
            set_domains: builder.set_domains,
            phase_count,
            data_count: builder.data_count,
            nat_count: builder.nat_count,
            set_count,
        })
    }

    pub(in crate::optimize::phase) fn phase_slot_count(&self) -> usize {
        self.phase_domains.len()
    }

    pub(in crate::optimize::phase) fn all_slots_of(&self, v: VarId) -> Vec<SlotRef> {
        self.var_slots[v.idx()].all_slots()
    }

    pub(in crate::optimize::phase) fn atom_index(&self, p: usize, atom: &Atom) -> Option<usize> {
        self.phase_domains[p].iter().position(|a| a == atom)
    }

    /// Map every leaf [`SlotRef`] in this layout to its `(VarId, Vec<SlotStep>)`
    /// path for runtime guard evaluation and symmetry slot-permutation queries.
    pub(in crate::optimize::phase) fn slot_paths(&self) -> BTreeMap<SlotRef, SlotPath> {
        fn walk(tree: &SlotTree, var: VarId, cur: &mut Vec<SlotStep>, out: &mut BTreeMap<SlotRef, SlotPath>) {
            match tree {
                SlotTree::Scalar(slot) => {
                    out.insert(*slot, SlotPath { var, steps: cur.clone() });
                }
                SlotTree::Map(entries) => {
                    for (k, child) in entries {
                        cur.push(SlotStep::Index(k.clone()));
                        walk(child, var, cur, out);
                        cur.pop();
                    }
                }
                SlotTree::Record(fields) => {
                    for (f, child) in fields {
                        cur.push(SlotStep::Field(f.clone()));
                        walk(child, var, cur, out);
                        cur.pop();
                    }
                }
            }
        }
        let mut out = BTreeMap::new();
        let mut cur = Vec::new();
        for (idx, tree) in self.var_slots.iter().enumerate() {
            walk(tree, VarId(idx as u32), &mut cur, &mut out);
        }
        out
    }

    /// Return all leaf slots under variable `v` at `prefix_path`, or `None` if
    /// any step in `prefix_path` does not match `v`'s [`SlotTree`].
    #[allow(dead_code)] // Stage-2 shared subtree query; exercised by `action_dep::tests`
    pub(in crate::optimize::phase) fn subtree_slots(&self, v: VarId, prefix_path: &[SlotStep]) -> Option<Vec<SlotRef>> {
        let mut cur = self.var_slots.get(v.idx())?;
        for step in prefix_path {
            cur = cur.child(step)?;
        }
        Some(cur.all_slots())
    }

    /// Resolve an unprimed state expression (`v`, `v[k1]`, `v[k1][k2]`, `v.f`,
    /// `v[k1].f`, etc.) to either a single leaf slot or an interior subtree.
    pub(in crate::optimize::phase) fn resolve_expr_slot(
        &self,
        ctx: EvalCtx<'_>,
        expr: &Expr,
        aliases: &BTreeMap<LocalId, Atom>,
    ) -> Option<SlotTarget<'_>> {
        let (v, steps) = peel_projection_spine(expr, false)?;
        let root = self.var_slots.get(v.idx())?;
        let (node, consumed) = root.walk_prefix(ctx, &steps, aliases);
        if consumed != steps.len() {
            return None;
        }
        match node {
            SlotTree::Scalar(s) => Some(SlotTarget::Leaf(*s)),
            other => Some(SlotTarget::Subtree(other)),
        }
    }

    /// Resolve an unprimed expression that reads a single leaf [`SlotRef`].
    pub(in crate::optimize::phase) fn resolve_leaf_slot(
        &self,
        ctx: EvalCtx<'_>,
        expr: &Expr,
        aliases: &BTreeMap<LocalId, Atom>,
    ) -> Option<SlotRef> {
        match self.resolve_expr_slot(ctx, expr, aliases)? {
            SlotTarget::Leaf(s) => Some(s),
            SlotTarget::Subtree(_) => None,
        }
    }
}

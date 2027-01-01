//! Phase-guard extraction, observation/action read classification, and
//! backward liveness dataflow for phase-dependent field masking.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::{builtins::Builtin as B, hir::*, visit};

use super::super::domain::{self, Atom, Domains};
use super::super::{peel_projection_spine, variable, Branch, CheckSpec, ProjStep, ProjectionPolicy};
use super::{Analysis, Control, Slot};

/// Visitor callbacks for the single context-aware state-predicate traversal
/// (`Analysis::walk_obs`).
pub(in crate::optimize::phase::liveness) trait ObsSink {
    fn step(&mut self) -> Option<()> {
        Some(())
    }
    fn proved_membership(&mut self, e: &Expr) -> Option<Option<Expr>>;
    fn fixed_domain(&mut self, e: &Expr) -> Option<Option<Expr>>;
    fn control_read(&mut self, e: &Expr, index: Option<Expr>) -> Option<Option<Expr>>;
    fn slot_read(&mut self, e: &Expr, slot: &Slot, index: Option<Expr>, allowed: &BTreeSet<Atom>) -> Option<Option<Expr>>;
    fn bare_projected_var(&mut self, e: &Expr, var: VarId) -> Option<Option<Expr>>;
    fn bare_control_var(&mut self, e: &Expr) -> Option<Option<Expr>>;
}

/// Phase-context narrowing for state predicates (`INVARIANT`, `CONSTRAINT`,
/// `init_props`), supporting phase-guarded observations such as
/// `ctrl = P => Q(slot)` and `\A k \in K : ctrl[k] = P => Q(m[k])`.
#[derive(Clone)]
pub(in crate::optimize::phase::liveness) enum ObsContext {
    Scalar(BTreeSet<Atom>),
    Keyed(BTreeMap<LocalId, BTreeSet<Atom>>),
}

#[derive(Clone, Default)]
pub(in crate::optimize::phase::liveness) struct PhaseGuards {
    scalar: Option<BTreeSet<Atom>>,
    keyed: BTreeMap<LocalId, BTreeSet<Atom>>,
}

impl ObsContext {
    pub(in crate::optimize::phase::liveness) fn all(phases: &BTreeSet<Atom>, keyed: bool) -> Self {
        if keyed {
            Self::Keyed(BTreeMap::new())
        } else {
            Self::Scalar(phases.clone())
        }
    }

    pub(in crate::optimize::phase::liveness) fn narrow(&self, guards: &PhaseGuards, phases: &BTreeSet<Atom>) -> Self {
        match self {
            Self::Scalar(cur) => match &guards.scalar {
                Some(g) => Self::Scalar(cur.intersection(g).cloned().collect()),
                None => Self::Scalar(cur.clone()),
            },
            Self::Keyed(cur) => {
                let mut next = cur.clone();
                for (l, g) in &guards.keyed {
                    let base = next.get(l).unwrap_or(phases);
                    let inter: BTreeSet<Atom> = base.intersection(g).cloned().collect();
                    next.insert(*l, inter);
                }
                Self::Keyed(next)
            }
        }
    }

    fn without_locals<'a>(&'a self, locals: &[LocalId]) -> Cow<'a, Self> {
        match self {
            Self::Scalar(_) => Cow::Borrowed(self),
            Self::Keyed(cur) if locals.is_empty() || !locals.iter().any(|l| cur.contains_key(l)) => Cow::Borrowed(self),
            Self::Keyed(cur) => {
                let mut next = cur.clone();
                for l in locals {
                    next.remove(l);
                }
                Cow::Owned(Self::Keyed(next))
            }
        }
    }

    pub(in crate::optimize::phase::liveness) fn phases_for<'a>(
        &'a self,
        reader: Option<LocalId>,
        all: &'a BTreeSet<Atom>,
    ) -> &'a BTreeSet<Atom> {
        match self {
            Self::Scalar(ps) => ps,
            Self::Keyed(map) => reader.and_then(|l| map.get(&l)).unwrap_or(all),
        }
    }
}

impl PhaseGuards {
    fn intersect(&mut self, other: Self, phases: &BTreeSet<Atom>) {
        if let Some(os) = other.scalar {
            self.scalar = Some(match self.scalar.take() {
                Some(cur) => cur.intersection(&os).cloned().collect(),
                None => phases.intersection(&os).cloned().collect(),
            });
        }
        for (l, og) in other.keyed {
            let base = self.keyed.get(&l).unwrap_or(phases);
            let inter: BTreeSet<Atom> = base.intersection(&og).cloned().collect();
            self.keyed.insert(l, inter);
        }
    }

    fn union_common(items: &[Self]) -> Self {
        let Some((first, rest)) = items.split_first() else {
            return Self::default();
        };
        let mut out = Self::default();
        if let Some(fs) = &first.scalar {
            if rest.iter().all(|g| g.scalar.is_some()) {
                let mut acc = fs.clone();
                for g in rest {
                    acc.extend(g.scalar.as_ref().unwrap().iter().cloned());
                }
                out.scalar = Some(acc);
            }
        }
        for (l, fg) in &first.keyed {
            if rest.iter().all(|g| g.keyed.contains_key(l)) {
                let mut acc = fg.clone();
                for g in rest {
                    acc.extend(g.keyed[l].iter().cloned());
                }
                out.keyed.insert(*l, acc);
            }
        }
        out
    }
}

/// Single shared classification for action-check expressions (`ACTION_CONSTRAINT`
/// and `action_props`), consumed identically by companion pruning, liveness
/// analysis, and Lean certificate lowering.
pub(in crate::optimize::phase::liveness) enum ActionRead<'e> {
    /// Keyed or scalar slot/control read (`r.f`, `r[k].f`, `v`, `v[k]`, optionally primed).
    Slot { slot: Option<Slot>, key: Option<&'e Expr>, map_primed: bool, key_primed: bool },
    /// Inductively proved membership (`v \in S`) that needs no slot values.
    ProvedMembership,
    /// Fixed-domain query (`DOMAIN v`) on a fixed-key map that needs no slot values.
    FixedDomain,
    /// Bare reference to the control variable (whole phase map, retained verbatim).
    ControlMap,
    /// `[action]_sub` whose stuttering subscript mentions no managed variable.
    BoxAction { action: &'e Expr, sub: &'e Expr },
    /// `UNCHANGED args` over unmanaged variables only.
    Unchanged(&'e [Expr]),
    /// Unsupported managed action shape (bare projected map, managed subscript,
    /// `<<A>>_v`, `@`, `ENABLED`, managed `UNCHANGED`/`Prime`, double-primed lookup).
    Unsupported,
    /// Ordinary composite expression: recurse on children.
    Recurse,
}

fn unprime(e: &Expr) -> (&Expr, bool) {
    if let ExprKind::Builtin { op: B::Prime, args } = &*e.kind {
        if let [inner] = args.as_slice() {
            return (inner, true);
        }
    }
    (e, false)
}

struct ActionLookupBase<'e> {
    var: VarId,
    key: Option<&'e Expr>,
    map_primed: bool,
    key_primed: bool,
    double_primed: bool,
}

/// Peel the variable or keyed-map base of an action slot read (`v`, `v'`,
/// `v[k]`, `v'[k]`, `(v[k])'`, or double-primed `(v'[k])'`), keeping outer
/// lookup primes local and delegating the projection spine to
/// [`peel_projection_spine`].
fn peel_action_lookup_base<'e>(e: &'e Expr, keyed: bool) -> Option<ActionLookupBase<'e>> {
    let (inner, lookup_primed) = unprime(e);
    let policy = if keyed { ProjectionPolicy::strict_allow_root_prime(1) } else { ProjectionPolicy::strict_unprimed(0) };
    let path = peel_projection_spine(inner, policy)?;
    match (keyed, path.steps.as_slice()) {
        (false, []) => {
            Some(ActionLookupBase { var: path.root, key: None, map_primed: lookup_primed, key_primed: false, double_primed: false })
        }
        (true, [ProjStep::Index([key])]) => Some(ActionLookupBase {
            var: path.root,
            key: Some(key),
            map_primed: lookup_primed || path.root_primed,
            key_primed: lookup_primed,
            double_primed: lookup_primed && path.root_primed,
        }),
        _ => None,
    }
}

/// Recognize a slot or control lookup (`r.f`, `r[k].f`, `v`, `v[k]`, with at
/// most one prime), returning `Some(ActionRead::Unsupported)` on a double-primed
/// lookup or `None` when `e` is not a slot/control read.
fn classify_action_slot_read<'e>(
    control: &Control,
    keys: Option<&BTreeSet<Atom>>,
    is_projected: &impl Fn(VarId) -> bool,
    e: &'e Expr,
) -> Option<ActionRead<'e>> {
    let keyed = keys.is_some();
    match control {
        Control::RecordField { var, field: ctrl_field } => {
            let ExprKind::Field { record, field } = &*e.kind else { return None };
            let base = peel_action_lookup_base(record, keyed)?;
            if base.var != *var {
                return None;
            }
            if base.double_primed {
                return Some(ActionRead::Unsupported);
            }
            let slot = if field == ctrl_field { None } else { Some(Slot::RecordField(field.clone())) };
            Some(ActionRead::Slot { slot, key: base.key, map_primed: base.map_primed, key_primed: base.key_primed })
        }
        Control::Var { var: ctrl } => {
            let base = peel_action_lookup_base(e, keyed)?;
            let slot = if base.var == *ctrl {
                None
            } else if is_projected(base.var) {
                Some(Slot::CompanionVar(base.var))
            } else {
                return None;
            };
            if base.double_primed {
                return Some(ActionRead::Unsupported);
            }
            Some(ActionRead::Slot { slot, key: base.key, map_primed: base.map_primed, key_primed: base.key_primed })
        }
    }
}

fn classify_action_expr<'e>(
    domains: &Domains,
    control: &Control,
    keys: Option<&BTreeSet<Atom>>,
    is_projected: &impl Fn(VarId) -> bool,
    e: &'e Expr,
) -> ActionRead<'e> {
    let is_control_var = |v: VarId| matches!(control, Control::Var { var } if v == *var);
    let is_managed = |v: VarId| v == control.var() || is_projected(v);
    let mentions_managed = |expr: &Expr| -> bool {
        fn rec(e: &Expr, is_managed: &impl Fn(VarId) -> bool) -> bool {
            if matches!(&*e.kind, ExprKind::Var(v) if is_managed(*v)) {
                return true;
            }
            let mut found = false;
            visit::children(e, &mut |c| found |= rec(c, is_managed));
            found
        }
        rec(expr, &is_managed)
    };

    // 1. Slot or control lookup (`r.f`, `r[k].f`, `v`, `v[k]`, with at most one prime).
    if let Some(hit) = classify_action_slot_read(control, keys, is_projected, e) {
        return hit;
    }

    // 2. Proved membership (`v \in S`) and fixed-domain queries (`DOMAIN v`).
    if let ExprKind::Builtin { op: B::In, args } = &*e.kind {
        if args.len() == 2
            && variable(&args[0], false).is_some_and(is_managed)
            && domains.belongs(&domains.vars[variable(&args[0], false).unwrap().idx()], &args[1])
        {
            return ActionRead::ProvedMembership;
        }
    }
    if keys.is_some() {
        if let ExprKind::Builtin { op: B::Domain, args } = &*e.kind {
            if args.len() == 1 && variable(&args[0], false).is_some_and(is_managed) {
                return ActionRead::FixedDomain;
            }
        }
    }

    // 3. Remaining managed variable / temporal-action shapes.
    match &*e.kind {
        ExprKind::Var(v) if is_projected(*v) => ActionRead::Unsupported,
        ExprKind::Var(v) if is_control_var(*v) => ActionRead::ControlMap,
        ExprKind::BoxAction { action, sub } => {
            if mentions_managed(sub) {
                ActionRead::Unsupported
            } else {
                ActionRead::BoxAction { action, sub }
            }
        }
        ExprKind::AngleAction { .. } | ExprKind::At => ActionRead::Unsupported,
        ExprKind::Builtin { op: B::Enabled, .. } => ActionRead::Unsupported,
        ExprKind::Builtin { op: B::Unchanged, args } => {
            if args.iter().any(mentions_managed) {
                ActionRead::Unsupported
            } else {
                ActionRead::Unchanged(args)
            }
        }
        ExprKind::Builtin { op: B::Prime, args } => {
            if args.iter().any(mentions_managed) {
                ActionRead::Unsupported
            } else {
                ActionRead::Recurse
            }
        }
        _ => ActionRead::Recurse,
    }
}

fn check_action_scope(
    domains: &Domains,
    control: &Control,
    keys: Option<&BTreeSet<Atom>>,
    is_projected: &impl Fn(VarId) -> bool,
    spec: CheckSpec<'_>,
) -> bool {
    fn walk(domains: &Domains, control: &Control, keys: Option<&BTreeSet<Atom>>, is_projected: &impl Fn(VarId) -> bool, e: &Expr) -> bool {
        match classify_action_expr(domains, control, keys, is_projected, e) {
            ActionRead::Slot { key, .. } => key.is_none_or(|k| walk(domains, control, keys, is_projected, k)),
            ActionRead::ProvedMembership | ActionRead::FixedDomain | ActionRead::ControlMap => true,
            ActionRead::BoxAction { action, .. } => walk(domains, control, keys, is_projected, action),
            ActionRead::Unchanged(args) => args.iter().all(|a| walk(domains, control, keys, is_projected, a)),
            ActionRead::Unsupported => false,
            ActionRead::Recurse => {
                let mut ok = true;
                visit::children(e, &mut |c| ok &= walk(domains, control, keys, is_projected, c));
                ok
            }
        }
    }
    spec.action_constraints.iter().chain(spec.action_props.iter()).all(|e| walk(domains, control, keys, is_projected, e))
}

pub(super) fn valid_control_action(domains: &Domains, ctrl: VarId, keys: Option<&BTreeSet<Atom>>, spec: CheckSpec<'_>) -> bool {
    check_action_scope(domains, &Control::Var { var: ctrl }, keys, &|_| false, spec)
}

pub(super) fn valid_companion_action(domains: &Domains, ctrl: VarId, v: VarId, keys: Option<&BTreeSet<Atom>>, spec: CheckSpec<'_>) -> bool {
    check_action_scope(domains, &Control::Var { var: ctrl }, keys, &|x| x == v, spec)
}

impl Analysis<'_> {
    pub(super) fn run_liveness(&mut self, step_pos: &[(Branch, Vec<usize>)], spec: CheckSpec<'_>) -> Option<()> {
        let root_ctx = ObsContext::all(self.phases, self.keys.is_some());
        for e in spec.all_state_preds() {
            self.read_obs(e, &root_ctx)?;
        }
        // Action checks preserve both endpoints of a step. A projected slot they
        // read is retained in every phase and stays observed, so the masked
        // representative keeps the exact value the check needs.
        for e in spec.action_constraints.iter().chain(spec.action_props.iter()) {
            self.action(e)?;
        }
        let mut edges = Vec::new();
        for (branch, bound_pos) in step_pos {
            let transfer = self.transfer_branch(branch)?;
            let mut context = self.phases.clone();
            // Process bounds placed at `term_pos == 0` (before any term in the branch).
            for (b, &pos) in branch.bounds.iter().zip(bound_pos.iter()) {
                if pos == 0 {
                    self.read(&b.set, &context, transfer.actor)?;
                }
            }
            for (idx, term) in branch.terms.iter().enumerate() {
                match &*term.kind {
                    ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 && variable(&args[0], true).is_some() => {
                        let lhs_var = variable(&args[0], true).unwrap();
                        match &self.control {
                            Control::RecordField { var, .. } if lhs_var == *var => {
                                for rhs in transfer.writes.values() {
                                    self.read(rhs, &context, transfer.actor)?;
                                }
                            }
                            Control::Var { var: ctrl } if lhs_var == *ctrl => {}
                            Control::Var { .. } if self.is_projected_var(lhs_var) => {
                                if let Some(rhs) = transfer.writes.get(&Slot::CompanionVar(lhs_var)) {
                                    self.read(rhs, &context, transfer.actor)?;
                                }
                            }
                            _ => {
                                self.read(&args[1], &context, transfer.actor)?;
                            }
                        }
                    }
                    ExprKind::Builtin { op: B::Unchanged, args } if args.len() == 1 => {
                        self.read_unchanged(&args[0])?;
                    }
                    _ => {
                        self.read(term, &context, transfer.actor)?;
                        if let Some(allowed) = self.guard(term, transfer.actor) {
                            context.retain(|p| allowed.contains(p));
                        }
                    }
                }
                let next_pos = idx + 1;
                for (b, &pos) in branch.bounds.iter().zip(bound_pos.iter()) {
                    if pos == next_pos {
                        self.read(&b.set, &context, transfer.actor)?;
                    }
                }
            }
            for source in context {
                let target = transfer.target.as_ref().unwrap_or(&source).clone();
                edges.push((source, target, transfer.writes.keys().cloned().collect::<BTreeSet<_>>()));
            }
        }
        loop {
            let mut changed = false;
            for (source, target, writes) in &edges {
                for (slot, live) in &mut self.live {
                    if !writes.contains(slot) && live.contains(target) {
                        changed |= live.insert(source.clone());
                    }
                }
            }
            if !changed {
                break;
            }
        }
        Some(())
    }

    /// Peel an unprimed lookup matching this analysis's control/key shape,
    /// returning `(root_var, optional_record_field, optional_index_expr)`.
    fn peel_unprimed_lookup<'e>(&self, e: &'e Expr) -> Option<(VarId, Option<&'e Arc<str>>, Option<&'e Expr>)> {
        let keyed = self.keys.is_some();
        match &self.control {
            Control::RecordField { .. } => {
                let path = peel_projection_spine(e, ProjectionPolicy::strict_unprimed(if keyed { 2 } else { 1 }))?;
                match (keyed, path.steps.as_slice()) {
                    (false, [ProjStep::Field(field)]) => Some((path.root, Some(field), None)),
                    (true, [ProjStep::Index([key]), ProjStep::Field(field)]) => Some((path.root, Some(field), Some(key))),
                    _ => None,
                }
            }
            Control::Var { .. } => {
                let path = peel_projection_spine(e, ProjectionPolicy::strict_unprimed(usize::from(keyed)))?;
                match (keyed, path.steps.as_slice()) {
                    (false, []) => Some((path.root, None, None)),
                    (true, [ProjStep::Index([key])]) => Some((path.root, None, Some(key))),
                    _ => None,
                }
            }
        }
    }

    /// Recognize a control-phase read (returning the optional index expression).
    pub(in crate::optimize::phase::liveness) fn control_read<'e>(&self, e: &'e Expr) -> Option<Option<&'e Expr>> {
        let (v, field, key) = self.peel_unprimed_lookup(e)?;
        match &self.control {
            Control::RecordField { var, field: ctrl_field } => (v == *var && field == Some(ctrl_field)).then_some(key),
            Control::Var { var } => (v == *var).then_some(key),
        }
    }

    /// Recognize a data-slot read, returning `(slot, optional_index_expr)`.
    pub(in crate::optimize::phase::liveness) fn slot_read<'e>(&self, e: &'e Expr) -> Option<(Slot, Option<&'e Expr>)> {
        let (v, field, key) = self.peel_unprimed_lookup(e)?;
        match &self.control {
            Control::RecordField { var, field: ctrl_field } => {
                let field = field?;
                (v == *var && field != ctrl_field).then(|| (Slot::RecordField(field.clone()), key))
            }
            Control::Var { .. } => self.is_projected_var(v).then_some((Slot::CompanionVar(v), key)),
        }
    }

    fn read(&mut self, e: &Expr, context: &BTreeSet<Atom>, actor: Option<LocalId>) -> Option<()> {
        if self.remaining == 0 {
            return None;
        }
        self.remaining -= 1;
        if let Some(index) = self.control_read(e) {
            if let Some(idx) = index {
                self.read(idx, context, actor)?;
            }
            return Some(());
        }
        if let Some((slot, index)) = self.slot_read(e) {
            if let Some(idx) = index {
                self.read(idx, context, actor)?;
            }
            let reader = index.and_then(|i| match &*i.kind {
                ExprKind::Local(l) => Some(*l),
                _ => None,
            });
            let phases = if self.keys.is_some() && (actor.is_none() || actor != reader) { self.phases } else { context };
            // Missing fields can fail; the record shape is retained, so no
            // stored value can affect that error.
            if let Some(live) = self.live.get_mut(&slot) {
                live.extend(phases.iter().cloned());
            }
            return Some(());
        }
        if self.is_proved_membership(e) || self.is_fixed_domain_read(e) {
            return Some(());
        }
        match &*e.kind {
            ExprKind::Var(v) if self.is_projected_var(*v) => match &self.control {
                Control::RecordField { .. } => {
                    for live in self.live.values_mut() {
                        live.extend(self.phases.iter().cloned());
                    }
                }
                Control::Var { .. } => {
                    if let Some(live) = self.live.get_mut(&Slot::CompanionVar(*v)) {
                        live.extend(self.phases.iter().cloned());
                    }
                }
            },
            ExprKind::Var(v) if matches!(&self.control, Control::Var { var } if *v == *var) => {}
            // These contexts change what a variable reference denotes. The
            // ordinary current-state read walk cannot justify a projection.
            ExprKind::Builtin { op: B::Prime, args }
                if args.len() == 1 && variable(&args[0], false).is_some_and(|v| !self.is_control_or_projected_var(v)) => {}
            ExprKind::At | ExprKind::Builtin { op: B::Prime | B::Enabled, .. } => return None,
            _ => {
                let mut valid = true;
                visit::children(e, &mut |child| {
                    valid &= self.read(child, context, actor).is_some();
                });
                if !valid {
                    return None;
                }
            }
        }
        Some(())
    }

    /// Single owner of phase-guarded observation traversal (`INVARIANT`,
    /// `init_props`, `CONSTRAINT`). Both backward liveness seeding (`read_obs`)
    /// and Lean certificate lowering (`walk_obs_expr`) walk state predicates
    /// through this method so short-circuit order, true/false branch narrowing,
    /// lexical binder shadowing across every binder-bearing `ExprKind`, and
    /// reader-key selection cannot diverge.
    pub(in crate::optimize::phase::liveness) fn walk_obs(
        &self,
        e: &Expr,
        ctx: &ObsContext,
        sink: &mut impl ObsSink,
        rebuild: bool,
    ) -> Option<Option<Expr>> {
        sink.step()?;
        if self.is_proved_membership(e) {
            return sink.proved_membership(e);
        }
        if self.is_fixed_domain_read(e) {
            return sink.fixed_domain(e);
        }
        if let Some(index) = self.control_read(e) {
            let masked_idx = match index {
                Some(idx) => self.walk_obs(idx, ctx, sink, rebuild)?,
                None => None,
            };
            return sink.control_read(e, masked_idx);
        }
        if let Some((slot, index)) = self.slot_read(e) {
            let reader = index.and_then(|i| match &*i.kind {
                ExprKind::Local(l) => Some(*l),
                _ => None,
            });
            let allowed = ctx.phases_for(reader, self.phases);
            let masked_idx = match index {
                Some(idx) => self.walk_obs(idx, ctx, sink, rebuild)?,
                None => None,
            };
            return sink.slot_read(e, &slot, masked_idx, allowed);
        }
        match &*e.kind {
            ExprKind::And(es) => {
                let mut cur = ctx.clone();
                let mut out = rebuild.then(|| Vec::with_capacity(es.len()));
                for item in es {
                    let m = self.walk_obs(item, &cur, sink, rebuild)?;
                    if let Some(out) = &mut out {
                        out.push(m?);
                    }
                    cur = cur.narrow(&self.implied_guards(item), self.phases);
                }
                return Some(out.map(|v| Expr::new(ExprKind::And(v), e.span)));
            }
            ExprKind::Or(es) => {
                let mut cur = ctx.clone();
                let mut out = rebuild.then(|| Vec::with_capacity(es.len()));
                for item in es {
                    let m = self.walk_obs(item, &cur, sink, rebuild)?;
                    if let Some(out) = &mut out {
                        out.push(m?);
                    }
                    cur = cur.narrow(&self.negated_guards(item), self.phases);
                }
                return Some(out.map(|v| Expr::new(ExprKind::Or(v), e.span)));
            }
            ExprKind::Builtin { op: B::Implies, args } if args.len() == 2 => {
                let lhs = self.walk_obs(&args[0], ctx, sink, rebuild)?;
                let narrowed = ctx.narrow(&self.implied_guards(&args[0]), self.phases);
                let rhs = self.walk_obs(&args[1], &narrowed, sink, rebuild)?;
                return Some(if rebuild {
                    Some(Expr::new(ExprKind::Builtin { op: B::Implies, args: vec![lhs?, rhs?] }, e.span))
                } else {
                    None
                });
            }
            ExprKind::If { cond, then, els } => {
                let c = self.walk_obs(cond, ctx, sink, rebuild)?;
                let then_ctx = ctx.narrow(&self.implied_guards(cond), self.phases);
                let else_ctx = ctx.narrow(&self.negated_guards(cond), self.phases);
                let t = self.walk_obs(then, &then_ctx, sink, rebuild)?;
                let el = self.walk_obs(els, &else_ctx, sink, rebuild)?;
                return Some(if rebuild { Some(Expr::new(ExprKind::If { cond: c?, then: t?, els: el? }, e.span)) } else { None });
            }
            ExprKind::Case { arms, other } => {
                let mut out_arms = rebuild.then(|| Vec::with_capacity(arms.len()));
                for (g, body) in arms {
                    let mg = self.walk_obs(g, ctx, sink, rebuild)?;
                    let arm_ctx = ctx.narrow(&self.implied_guards(g), self.phases);
                    let mb = self.walk_obs(body, &arm_ctx, sink, rebuild)?;
                    if let Some(out_arms) = &mut out_arms {
                        out_arms.push((mg?, mb?));
                    }
                }
                let out_other = match other {
                    Some(o) => {
                        let mo = self.walk_obs(o, ctx, sink, rebuild)?;
                        if rebuild {
                            Some(mo?)
                        } else {
                            None
                        }
                    }
                    None => None,
                };
                return Some(out_arms.map(|arms| Expr::new(ExprKind::Case { arms, other: out_other }, e.span)));
            }
            ExprKind::Var(v) if self.is_projected_var(*v) => return sink.bare_projected_var(e, *v),
            ExprKind::Var(v) if matches!(&self.control, Control::Var { var } if *v == *var) => return sink.bare_control_var(e),
            ExprKind::At | ExprKind::Builtin { op: B::Prime | B::Enabled, .. } => return None,
            _ => {}
        }
        // Unified binder-scoped descent covering Quant, FnConstruct, SetMap,
        // SetFilter, Choose, Lambda, QuantUnbounded, TemporalQuant, and all
        // remaining composite nodes in canonical lexical order.
        let mut shadowed = Vec::new();
        if rebuild {
            let mut result = e.clone();
            let valid = visit::for_each_scoped_child_mut(&mut result, &mut shadowed, &mut |child, sh| {
                let child_ctx = ctx.without_locals(sh);
                if let Some(Some(m)) = self.walk_obs(child, &child_ctx, sink, true) {
                    *child = m;
                    true
                } else {
                    false
                }
            });
            valid.then_some(Some(result))
        } else {
            let valid = visit::for_each_scoped_child(e, &mut shadowed, &mut |child, sh| {
                let child_ctx = ctx.without_locals(sh);
                self.walk_obs(child, &child_ctx, sink, false).is_some()
            });
            valid.then_some(None)
        }
    }

    /// Scan a state predicate (`INVARIANT`, `init_props`, `CONSTRAINT`), narrowing
    /// observed phases under phase guards (`=>`, `/\`, `\/`, `IF`, `CASE`).
    fn read_obs(&mut self, e: &Expr, ctx: &ObsContext) -> Option<()> {
        struct LivenessObsSink<'a> {
            control: &'a Control,
            phases: &'a BTreeSet<Atom>,
            live: BTreeMap<Slot, BTreeSet<Atom>>,
            remaining: usize,
        }
        impl ObsSink for LivenessObsSink<'_> {
            fn step(&mut self) -> Option<()> {
                if self.remaining == 0 {
                    return None;
                }
                self.remaining -= 1;
                Some(())
            }
            fn proved_membership(&mut self, _e: &Expr) -> Option<Option<Expr>> {
                Some(None)
            }
            fn fixed_domain(&mut self, _e: &Expr) -> Option<Option<Expr>> {
                Some(None)
            }
            fn control_read(&mut self, _e: &Expr, _index: Option<Expr>) -> Option<Option<Expr>> {
                Some(None)
            }
            fn slot_read(&mut self, _e: &Expr, slot: &Slot, _index: Option<Expr>, allowed: &BTreeSet<Atom>) -> Option<Option<Expr>> {
                if let Some(live) = self.live.get_mut(slot) {
                    live.extend(allowed.iter().cloned());
                }
                Some(None)
            }
            fn bare_projected_var(&mut self, _e: &Expr, var: VarId) -> Option<Option<Expr>> {
                match self.control {
                    Control::RecordField { .. } => {
                        for live in self.live.values_mut() {
                            live.extend(self.phases.iter().cloned());
                        }
                    }
                    Control::Var { .. } => {
                        if let Some(live) = self.live.get_mut(&Slot::CompanionVar(var)) {
                            live.extend(self.phases.iter().cloned());
                        }
                    }
                }
                Some(None)
            }
            fn bare_control_var(&mut self, _e: &Expr) -> Option<Option<Expr>> {
                Some(None)
            }
        }
        let mut sink = LivenessObsSink {
            control: &self.control,
            phases: self.phases,
            live: std::mem::take(&mut self.live),
            remaining: self.remaining,
        };
        let res = self.walk_obs(e, ctx, &mut sink, false);
        self.live = sink.live;
        self.remaining = sink.remaining;
        res.map(|_| ())
    }

    pub(in crate::optimize::phase::liveness) fn is_proved_membership(&self, e: &Expr) -> bool {
        let ExprKind::Builtin { op: B::In, args } = &*e.kind else { return false };
        if args.len() != 2 {
            return false;
        }
        let Some(v) = variable(&args[0], false) else { return false };
        self.is_control_or_projected_var(v) && self.domains.belongs(&self.domains.vars[v.idx()], &args[1])
    }

    pub(in crate::optimize::phase::liveness) fn is_fixed_domain_read(&self, e: &Expr) -> bool {
        if self.keys.is_none() {
            return false;
        }
        let ExprKind::Builtin { op: B::Domain, args } = &*e.kind else { return false };
        args.len() == 1 && variable(&args[0], false).is_some_and(|v| self.is_control_or_projected_var(v))
    }

    /// Shared action-read classifier consumed by both `Analysis::action` and
    /// `walk_action_expr`.
    pub(in crate::optimize::phase::liveness) fn classify_action_read<'e>(&self, e: &'e Expr) -> ActionRead<'e> {
        classify_action_expr(self.domains, &self.control, self.keys, &|v| self.is_projected_var(v), e)
    }

    /// Action predicates read both endpoints (`s` and `t`). Every slot they
    /// read must be preserved in every phase; whole-record/map, `UNCHANGED` and
    /// `ENABLED` shapes are refused because the projection cannot justify them.
    fn action(&mut self, e: &Expr) -> Option<()> {
        if self.remaining == 0 {
            return None;
        }
        self.remaining -= 1;
        match self.classify_action_read(e) {
            ActionRead::Slot { slot, key, .. } => {
                if let Some(slot) = slot {
                    let live = self.live.get_mut(&slot)?;
                    live.extend(self.phases.iter().cloned());
                }
                // Reads inside the key expression are reads too.
                if let Some(key) = key {
                    self.action(key)?;
                }
                Some(())
            }
            ActionRead::ProvedMembership | ActionRead::FixedDomain | ActionRead::ControlMap => Some(()),
            ActionRead::BoxAction { action, .. } => self.action(action),
            ActionRead::Unchanged(args) => {
                for a in args {
                    self.action(a)?;
                }
                Some(())
            }
            ActionRead::Unsupported => None,
            ActionRead::Recurse => {
                let mut valid = true;
                visit::children(e, &mut |child| valid &= self.action(child).is_some());
                valid.then_some(())
            }
        }
    }

    pub(in crate::optimize::phase::liveness) fn mentions_any_managed(&self, e: &Expr) -> bool {
        if matches!(&*e.kind, ExprKind::Var(v) if self.is_control_or_projected_var(*v)) {
            return true;
        }
        let mut found = false;
        visit::children(e, &mut |c| found |= self.mentions_any_managed(c));
        found
    }

    fn read_unchanged(&mut self, e: &Expr) -> Option<()> {
        match &*e.kind {
            ExprKind::Var(_) => Some(()),
            ExprKind::Tuple(es) => {
                for e in es {
                    self.read_unchanged(e)?;
                }
                Some(())
            }
            _ => None,
        }
    }

    /// Recognize an atomic phase guard (`ctrl = p`, `ctrl /= p`, `ctrl \in S`,
    /// `ctrl \notin S`), returning `(optional_local_key, phases_when_true)`.
    fn atomic_phase_guard(&self, e: &Expr) -> Option<(Option<LocalId>, BTreeSet<Atom>)> {
        let ExprKind::Builtin { op, args } = &*e.kind else { return None };
        if args.len() != 2 {
            return None;
        }
        let extract_reader = |idx: Option<&Expr>| -> Option<Option<LocalId>> {
            match (self.keys.is_some(), idx) {
                (false, None) => Some(None),
                (true, Some(k)) => match &*k.kind {
                    ExprKind::Local(l) => Some(Some(*l)),
                    _ => None,
                },
                _ => None,
            }
        };
        let (reader, tested, negate) = match op {
            B::Eq | B::Neq => {
                let neg = matches!(op, B::Neq);
                if let Some(idx) = self.control_read(&args[0]) {
                    (extract_reader(idx)?, BTreeSet::from([self.domains.atom_value(&args[1])?]), neg)
                } else if let Some(idx) = self.control_read(&args[1]) {
                    (extract_reader(idx)?, BTreeSet::from([self.domains.atom_value(&args[0])?]), neg)
                } else {
                    return None;
                }
            }
            B::In | B::NotIn => {
                let idx = self.control_read(&args[0])?;
                (extract_reader(idx)?, self.domains.exact_set(&args[1])?, matches!(op, B::NotIn))
            }
            _ => return None,
        };
        let mut union = self.phases.clone();
        union.extend(tested.iter().cloned());
        if !domain::compatible(&union) {
            return None;
        }
        let allowed =
            if negate { self.phases.difference(&tested).cloned().collect() } else { self.phases.intersection(&tested).cloned().collect() };
        Some((reader, allowed))
    }

    pub(in crate::optimize::phase::liveness) fn guard(&self, e: &Expr, actor: Option<LocalId>) -> Option<BTreeSet<Atom>> {
        if let ExprKind::Builtin { op: B::Not, args } = &*e.kind {
            if args.len() == 1 {
                let (reader, allowed) = self.atomic_phase_guard(&args[0])?;
                if reader != actor || (self.keys.is_some() && actor.is_none()) {
                    return None;
                }
                return Some(self.phases.difference(&allowed).cloned().collect());
            }
        }
        let (reader, allowed) = self.atomic_phase_guard(e)?;
        if reader != actor || (self.keys.is_some() && actor.is_none()) {
            return None;
        }
        Some(allowed)
    }

    /// Phase restrictions guaranteed to hold whenever `e` evaluates to `TRUE`.
    pub(in crate::optimize::phase::liveness) fn implied_guards(&self, e: &Expr) -> PhaseGuards {
        let mut out = PhaseGuards::default();
        if let Some((reader, allowed)) = self.atomic_phase_guard(e) {
            match reader {
                None => out.scalar = Some(allowed),
                Some(l) => {
                    out.keyed.insert(l, allowed);
                }
            }
            return out;
        }
        match &*e.kind {
            ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => self.negated_guards(&args[0]),
            ExprKind::And(es) => {
                for item in es {
                    out.intersect(self.implied_guards(item), self.phases);
                }
                out
            }
            ExprKind::Or(es) if !es.is_empty() => {
                let items: Vec<_> = es.iter().map(|item| self.implied_guards(item)).collect();
                PhaseGuards::union_common(&items)
            }
            _ => out,
        }
    }

    /// Phase restrictions guaranteed to hold whenever `e` evaluates to `FALSE`.
    pub(in crate::optimize::phase::liveness) fn negated_guards(&self, e: &Expr) -> PhaseGuards {
        let mut out = PhaseGuards::default();
        if let Some((reader, allowed)) = self.atomic_phase_guard(e) {
            let neg: BTreeSet<Atom> = self.phases.difference(&allowed).cloned().collect();
            match reader {
                None => out.scalar = Some(neg),
                Some(l) => {
                    out.keyed.insert(l, neg);
                }
            }
            return out;
        }
        match &*e.kind {
            ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => self.implied_guards(&args[0]),
            ExprKind::Or(es) => {
                for item in es {
                    out.intersect(self.negated_guards(item), self.phases);
                }
                out
            }
            ExprKind::And(es) if es.len() == 1 => self.negated_guards(&es[0]),
            ExprKind::Builtin { op: B::Implies, args } if args.len() == 2 => {
                out.intersect(self.implied_guards(&args[0]), self.phases);
                out.intersect(self.negated_guards(&args[1]), self.phases);
                out
            }
            _ => out,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::optimize::phase::{branches_positioned, domain::Domains, sym_norm::SymNormalizer};
    use crate::Program;
    use std::sync::Arc;
    use tlx_front::cfg::parse_cfg;

    fn sp() -> Span {
        Span::default()
    }

    fn ex(kind: ExprKind) -> Expr {
        Expr::new(kind, sp())
    }

    fn atom_str(s: &str) -> Atom {
        Atom::Str(Arc::from(s))
    }

    fn phases_set(names: &[&str]) -> BTreeSet<Atom> {
        names.iter().map(|s| atom_str(s)).collect()
    }

    fn keys_set() -> BTreeSet<Atom> {
        BTreeSet::from([Atom::Num(1), Atom::Num(2)])
    }

    fn keyed_companion_fixture() -> (Domains, BTreeSet<Atom>, BTreeSet<Atom>) {
        let src = r#"---- MODULE WalkObsFixture ----
EXTENDS Naturals
VARIABLES pc, buf
Init == pc = [k \in {1, 2} |-> "idle"] /\ buf = [k \in {1, 2} |-> 0]
Next == \E k \in {1, 2}, n \in {0, 1} :
          /\ pc[k] = "idle"
          /\ pc' = [pc EXCEPT ![k] = "busy"]
          /\ buf' = [buf EXCEPT ![k] = n]
====
"#;
        let dir = tlx_testkit::TempDir::new("walk-obs-fixture");
        let path = dir.write("WalkObsFixture.tla", src);
        let mut p = Program::load(&path, &[]).unwrap();
        p.resolve_all_root();
        let cfg = parse_cfg("INIT Init\nNEXT Next\n").unwrap();
        let [init_e, next_e] = ["Init", "Next"].map(|name| {
            let Some(RootSymbol::Def(id)) = p.lookup_root(name) else { panic!("missing {name}") };
            Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
        });
        let mut norm = SymNormalizer::for_phase_with_config(&p, &cfg);
        let init_n = norm.normalize(&init_e).unwrap();
        let next_n = norm.normalize(&next_e).unwrap();
        let initial: Vec<_> = branches_positioned(&init_n).unwrap().into_iter().map(|(b, _)| b).collect();
        let steps: Vec<_> = branches_positioned(&next_n).unwrap().into_iter().map(|(b, _)| b).collect();
        let domains = Domains::infer(&p, &cfg, &initial, &steps).unwrap();
        (domains, phases_set(&["idle", "busy"]), keys_set())
    }

    fn make_companion_analysis<'a>(domains: &'a Domains, phases: &'a BTreeSet<Atom>, keys: &'a BTreeSet<Atom>) -> Analysis<'a> {
        let mut live = BTreeMap::new();
        live.insert(Slot::CompanionVar(VarId(1)), BTreeSet::new());
        Analysis {
            domains,
            control: Control::Var { var: VarId(0) },
            phases,
            keys: Some(keys),
            live,
            projected_vars: BTreeSet::from([VarId(1)]),
            remaining: 100_000,
        }
    }

    fn pc_at(local: LocalId) -> Expr {
        ex(ExprKind::FnApp { func: ex(ExprKind::Var(VarId(0))), args: vec![ex(ExprKind::Local(local))] })
    }

    fn buf_at(local: LocalId) -> Expr {
        ex(ExprKind::FnApp { func: ex(ExprKind::Var(VarId(1))), args: vec![ex(ExprKind::Local(local))] })
    }

    fn eq(lhs: Expr, rhs: Expr) -> Expr {
        ex(ExprKind::Builtin { op: B::Eq, args: vec![lhs, rhs] })
    }

    fn implies(lhs: Expr, rhs: Expr) -> Expr {
        ex(ExprKind::Builtin { op: B::Implies, args: vec![lhs, rhs] })
    }

    fn num_set(ns: &[i128]) -> Expr {
        ex(ExprKind::SetEnum(ns.iter().map(|&n| ex(ExprKind::Num(n))).collect()))
    }

    /// Verify both `read_obs` (`rebuild = false`) and `walk_obs(..., rebuild = true)`
    /// agree on the exact observed phase set for `Slot::CompanionVar(VarId(1))`.
    fn observed_phases(e: &Expr) -> BTreeSet<Atom> {
        struct RecordingSink {
            seen: BTreeSet<Atom>,
        }
        impl ObsSink for RecordingSink {
            fn proved_membership(&mut self, e: &Expr) -> Option<Option<Expr>> {
                Some(Some(e.clone()))
            }
            fn fixed_domain(&mut self, e: &Expr) -> Option<Option<Expr>> {
                Some(Some(e.clone()))
            }
            fn control_read(&mut self, e: &Expr, _index: Option<Expr>) -> Option<Option<Expr>> {
                Some(Some(e.clone()))
            }
            fn slot_read(&mut self, e: &Expr, slot: &Slot, _index: Option<Expr>, allowed: &BTreeSet<Atom>) -> Option<Option<Expr>> {
                if *slot == Slot::CompanionVar(VarId(1)) {
                    self.seen.extend(allowed.iter().cloned());
                }
                Some(Some(e.clone()))
            }
            fn bare_projected_var(&mut self, _e: &Expr, _var: VarId) -> Option<Option<Expr>> {
                None
            }
            fn bare_control_var(&mut self, e: &Expr) -> Option<Option<Expr>> {
                Some(Some(e.clone()))
            }
        }
        let (domains, phases, keys) = keyed_companion_fixture();
        let mut a = make_companion_analysis(&domains, &phases, &keys);
        let root_ctx = ObsContext::all(&phases, true);
        a.read_obs(e, &root_ctx).expect("read_obs succeeds");
        let read_live = a.live[&Slot::CompanionVar(VarId(1))].clone();

        let mut sink = RecordingSink { seen: BTreeSet::new() };
        let rebuilt = a.walk_obs(e, &root_ctx, &mut sink, true).expect("walk_obs rebuild succeeds");
        assert!(rebuilt.is_some(), "rebuild=true must return reconstructed Expr");
        assert_eq!(read_live, sink.seen, "rebuild=false and rebuild=true must record identical phases");
        read_live
    }

    #[test]
    fn walk_obs_shadows_lambda_unbounded_and_temporal_quant_binders() {
        let k = LocalId(0);
        let other = LocalId(1);
        let guard = eq(pc_at(k), ex(ExprKind::Str("busy".into())));
        let read_k = eq(buf_at(k), ex(ExprKind::Num(0)));
        let read_other = eq(buf_at(other), ex(ExprKind::Num(0)));
        let busy_only = phases_set(&["busy"]);
        let all_phases = phases_set(&["idle", "busy"]);

        let builders: [(&str, fn(Vec<LocalId>, Expr) -> Expr); 3] = [
            ("Lambda", |params, body| ex(ExprKind::Lambda { params, body })),
            ("QuantUnbounded", |vars, body| ex(ExprKind::QuantUnbounded { kind: QuantKind::Forall, vars, body })),
            ("TemporalQuant", |vars, body| ex(ExprKind::TemporalQuant { kind: QuantKind::Exists, vars, body })),
        ];
        for (name, build) in builders {
            // Parameter shadows guarded outer local `k`: reading `buf[k]` inside MUST see all phases.
            let shadowed = implies(guard.clone(), build(vec![k], read_k.clone()));
            assert_eq!(observed_phases(&shadowed), all_phases, "{name}: shadowed binder must clear outer phase guard");

            // Parameter does NOT shadow `k`: reading outer `buf[k]` retains narrowed `{"busy"}`.
            let captured = implies(guard.clone(), build(vec![other], read_k.clone()));
            assert_eq!(observed_phases(&captured), busy_only, "{name}: non-shadowing binder preserves outer phase guard");

            // Reading the inner unguarded parameter `buf[other]` MUST see all phases.
            let inner_read = implies(guard.clone(), build(vec![other], read_other.clone()));
            assert_eq!(observed_phases(&inner_read), all_phases, "{name}: inner binder read must see all phases");
        }
    }

    #[test]
    fn walk_obs_sequential_multi_binder_scoping_across_two_and_three_binders() {
        let k = LocalId(0);
        let a = LocalId(1);
        let b = LocalId(2);
        let c = LocalId(3);
        let guard = eq(pc_at(k), ex(ExprKind::Str("busy".into())));
        let busy_only = phases_set(&["busy"]);
        let all_phases = phases_set(&["idle", "busy"]);

        let set_reading_k = ex(ExprKind::SetEnum(vec![buf_at(k)]));
        let body_reading_k = eq(buf_at(k), ex(ExprKind::Num(0)));

        // Non-shadowing 2-binder and 3-binder Quant / FnConstruct / SetMap keep `k` narrowed to `{"busy"}`.
        let non_shadow_2 = vec![
            Bound { vars: BoundVars::Many(vec![a]), set: set_reading_k.clone() },
            Bound { vars: BoundVars::Many(vec![b]), set: set_reading_k.clone() },
        ];
        let non_shadow_3 = vec![
            Bound { vars: BoundVars::Many(vec![a]), set: set_reading_k.clone() },
            Bound { vars: BoundVars::Many(vec![b]), set: set_reading_k.clone() },
            Bound { vars: BoundVars::Many(vec![c]), set: set_reading_k.clone() },
        ];
        for bounds in [&non_shadow_2, &non_shadow_3] {
            for node in [
                ex(ExprKind::Quant { kind: QuantKind::Forall, bounds: bounds.clone(), body: body_reading_k.clone() }),
                ex(ExprKind::FnConstruct { bounds: bounds.clone(), body: buf_at(k) }),
                ex(ExprKind::SetMap { expr: buf_at(k), bounds: bounds.clone() }),
            ] {
                assert_eq!(observed_phases(&implies(guard.clone(), node)), busy_only);
            }
        }

        // Shadowing `k` in binder 1 leaves binder 1's own set narrowed, while binder 2's set sees all phases.
        let shadow_mid_bounds = vec![
            Bound { vars: BoundVars::Many(vec![a]), set: num_set(&[1, 2]) },
            Bound { vars: BoundVars::Many(vec![k]), set: set_reading_k.clone() },
            Bound { vars: BoundVars::Many(vec![c]), set: set_reading_k.clone() },
        ];
        let shadow_last_bounds = vec![
            Bound { vars: BoundVars::Many(vec![a]), set: set_reading_k.clone() },
            Bound { vars: BoundVars::Many(vec![k]), set: set_reading_k.clone() },
        ];
        // When `buf[k]` is only in the shadowing binder's OWN domain set (before `k` enters scope) and body is `TRUE`,
        // `k` is still narrowed to `{"busy"}`.
        let own_set_only =
            ex(ExprKind::Quant { kind: QuantKind::Forall, bounds: shadow_last_bounds.clone(), body: ex(ExprKind::Bool(true)) });
        assert_eq!(observed_phases(&implies(guard.clone(), own_set_only)), busy_only);

        // When `buf[k]` appears in a later bound's set or in the body after `k` is shadowed, all phases are live.
        for node in [
            ex(ExprKind::Quant { kind: QuantKind::Forall, bounds: shadow_mid_bounds.clone(), body: ex(ExprKind::Bool(true)) }),
            ex(ExprKind::FnConstruct { bounds: shadow_last_bounds.clone(), body: buf_at(k) }),
            ex(ExprKind::SetMap { expr: buf_at(k), bounds: shadow_last_bounds.clone() }),
        ] {
            assert_eq!(observed_phases(&implies(guard.clone(), node)), all_phases);
        }

        // SetFilter and Choose: bound set keeps outer guard; predicate/body after shadowing `k` sees all phases.
        let sf_set_only = ex(ExprKind::SetFilter {
            bound: Bound { vars: BoundVars::Many(vec![k]), set: set_reading_k.clone() },
            pred: ex(ExprKind::Bool(true)),
        });
        let sf_pred = ex(ExprKind::SetFilter {
            bound: Bound { vars: BoundVars::Many(vec![k]), set: num_set(&[1, 2]) },
            pred: body_reading_k.clone(),
        });
        assert_eq!(observed_phases(&implies(guard.clone(), sf_set_only)), busy_only);
        assert_eq!(observed_phases(&implies(guard.clone(), sf_pred)), all_phases);

        let choose_set_only =
            ex(ExprKind::Choose { vars: BoundVars::Many(vec![k]), set: Some(set_reading_k), body: ex(ExprKind::Bool(true)) });
        let choose_body = ex(ExprKind::Choose { vars: BoundVars::Many(vec![k]), set: None, body: body_reading_k });
        assert_eq!(observed_phases(&implies(guard.clone(), choose_set_only)), busy_only);
        assert_eq!(observed_phases(&implies(guard, choose_body)), all_phases);
    }

    #[test]
    fn walk_obs_guard_operand_order_invariance() {
        let k = LocalId(0);
        let busy_only = phases_set(&["busy"]);
        let read_k = eq(buf_at(k), ex(ExprKind::Num(0)));

        let guards = [
            eq(pc_at(k), ex(ExprKind::Str("busy".into()))),
            eq(ex(ExprKind::Str("busy".into())), pc_at(k)),
            ex(ExprKind::Builtin { op: B::Neq, args: vec![pc_at(k), ex(ExprKind::Str("idle".into()))] }),
            ex(ExprKind::Builtin { op: B::Neq, args: vec![ex(ExprKind::Str("idle".into())), pc_at(k)] }),
            ex(ExprKind::Builtin { op: B::Not, args: vec![eq(ex(ExprKind::Str("idle".into())), pc_at(k))] }),
            ex(ExprKind::Builtin { op: B::In, args: vec![pc_at(k), ex(ExprKind::SetEnum(vec![ex(ExprKind::Str("busy".into()))]))] }),
            ex(ExprKind::Builtin { op: B::NotIn, args: vec![pc_at(k), ex(ExprKind::SetEnum(vec![ex(ExprKind::Str("idle".into()))]))] }),
        ];
        for g in guards {
            assert_eq!(observed_phases(&implies(g.clone(), read_k.clone())), busy_only);
            assert_eq!(observed_phases(&ex(ExprKind::And(vec![g.clone(), read_k.clone()]))), busy_only);
            assert_eq!(
                observed_phases(&ex(ExprKind::If { cond: g.clone(), then: read_k.clone(), els: ex(ExprKind::Bool(true)) })),
                busy_only
            );
            assert_eq!(
                observed_phases(&ex(ExprKind::Case { arms: vec![(g, read_k.clone())], other: Some(ex(ExprKind::Bool(true))) })),
                busy_only
            );
        }
    }

    fn var(id: u32) -> Expr {
        ex(ExprKind::Var(VarId(id)))
    }

    fn field(record: Expr, name: &str) -> Expr {
        ex(ExprKind::Field { record, field: name.into() })
    }

    fn idx(func: Expr, args: Vec<Expr>) -> Expr {
        ex(ExprKind::FnApp { func, args })
    }

    fn prime(inner: Expr) -> Expr {
        ex(ExprKind::Builtin { op: B::Prime, args: vec![inner] })
    }

    fn tlc_eval(inner: Expr) -> Expr {
        ex(ExprKind::Builtin { op: B::TLCEval, args: vec![inner] })
    }

    fn assert_action_slot(
        res: Option<ActionRead<'_>>,
        expect_slot: Option<Slot>,
        expect_has_key: bool,
        expect_map_primed: bool,
        expect_key_primed: bool,
    ) {
        match res {
            Some(ActionRead::Slot { slot, key, map_primed, key_primed }) => {
                assert_eq!(slot, expect_slot);
                assert_eq!(key.is_some(), expect_has_key);
                assert_eq!(map_primed, expect_map_primed);
                assert_eq!(key_primed, expect_key_primed);
            }
            _ => panic!("expected ActionRead::Slot"),
        }
    }

    #[test]
    fn classify_action_slot_read_preserves_record_field_prime_wrapper_and_depth_boundaries() {
        let keys = keys_set();
        let k = ex(ExprKind::Local(LocalId(0)));
        let k_primed = prime(var(2));
        let no_proj = |_: VarId| false;
        let rec_ctrl = Control::RecordField { var: VarId(0), field: "mode".into() };

        // Unkeyed RecordField (`r.mode`, `r'.mode`, `r.buf`).
        assert_action_slot(classify_action_slot_read(&rec_ctrl, None, &no_proj, &field(var(0), "mode")), None, false, false, false);
        assert_action_slot(classify_action_slot_read(&rec_ctrl, None, &no_proj, &field(prime(var(0)), "mode")), None, false, true, false);
        assert_action_slot(
            classify_action_slot_read(&rec_ctrl, None, &no_proj, &field(var(0), "buf")),
            Some(Slot::RecordField("buf".into())),
            false,
            false,
            false,
        );
        for bad in [
            prime(field(var(0), "mode")),
            field(prime(prime(var(0))), "mode"),
            idx(var(0), vec![ex(ExprKind::Str("mode".into()))]),
            field(idx(var(0), vec![k.clone()]), "mode"),
            field(tlc_eval(var(0)), "mode"),
            tlc_eval(field(var(0), "mode")),
            field(var(1), "mode"),
            field(ex(ExprKind::Local(LocalId(0))), "mode"),
        ] {
            assert!(classify_action_slot_read(&rec_ctrl, None, &no_proj, &bad).is_none(), "unkeyed rec reject {bad:?}");
        }

        // Keyed RecordField (`r[k].f`, `r'[k].f`, `(r[k])'.f`, `(r'[k])'.f`, `r[k'].f`, `(r[k'])'.f`).
        assert_action_slot(
            classify_action_slot_read(&rec_ctrl, Some(&keys), &no_proj, &field(idx(var(0), vec![k.clone()]), "mode")),
            None,
            true,
            false,
            false,
        );
        assert_action_slot(
            classify_action_slot_read(&rec_ctrl, Some(&keys), &no_proj, &field(idx(prime(var(0)), vec![k.clone()]), "buf")),
            Some(Slot::RecordField("buf".into())),
            true,
            true,
            false,
        );
        assert_action_slot(
            classify_action_slot_read(&rec_ctrl, Some(&keys), &no_proj, &field(prime(idx(var(0), vec![k.clone()])), "buf")),
            Some(Slot::RecordField("buf".into())),
            true,
            true,
            true,
        );
        assert_action_slot(
            classify_action_slot_read(&rec_ctrl, Some(&keys), &no_proj, &field(idx(var(0), vec![k_primed.clone()]), "buf")),
            Some(Slot::RecordField("buf".into())),
            true,
            false,
            false,
        );
        assert_action_slot(
            classify_action_slot_read(&rec_ctrl, Some(&keys), &no_proj, &field(prime(idx(var(0), vec![k_primed])), "buf")),
            Some(Slot::RecordField("buf".into())),
            true,
            true,
            true,
        );
        assert!(matches!(
            classify_action_slot_read(&rec_ctrl, Some(&keys), &no_proj, &field(prime(idx(prime(var(0)), vec![k.clone()])), "buf")),
            Some(ActionRead::Unsupported)
        ));
        // Double-primed lookup on an UNMANAGED var returns `None`, not `Unsupported`.
        assert!(classify_action_slot_read(&rec_ctrl, Some(&keys), &no_proj, &field(prime(idx(prime(var(2)), vec![k.clone()])), "buf"))
            .is_none());
        for bad in [
            field(var(0), "mode"),
            prime(field(idx(var(0), vec![k.clone()]), "mode")),
            field(idx(prime(prime(var(0))), vec![k.clone()]), "mode"),
            field(prime(prime(idx(var(0), vec![k.clone()]))), "mode"),
            idx(idx(var(0), vec![k.clone()]), vec![ex(ExprKind::Str("mode".into()))]),
            field(idx(var(0), vec![k.clone(), k.clone()]), "mode"),
            field(idx(idx(var(0), vec![k.clone()]), vec![k.clone()]), "mode"),
            field(tlc_eval(idx(var(0), vec![k.clone()])), "mode"),
            field(idx(tlc_eval(var(0)), vec![k.clone()]), "mode"),
        ] {
            assert!(classify_action_slot_read(&rec_ctrl, Some(&keys), &no_proj, &bad).is_none(), "keyed rec reject {bad:?}");
        }

        // `control_read` and `slot_read` on unkeyed and keyed RecordField accept exact unprimed shapes only.
        let (domains, phases, fix_keys) = keyed_companion_fixture();
        let make_rec_analysis = |ks| Analysis {
            domains: &domains,
            control: rec_ctrl.clone(),
            phases: &phases,
            keys: ks,
            live: BTreeMap::new(),
            projected_vars: BTreeSet::new(),
            remaining: 100,
        };
        let a_unkeyed = make_rec_analysis(None);
        assert!(a_unkeyed.control_read(&field(var(0), "mode")).is_some_and(|o| o.is_none()));
        assert!(a_unkeyed.slot_read(&field(var(0), "buf")).is_some_and(|(s, o)| s == Slot::RecordField("buf".into()) && o.is_none()));
        assert!(a_unkeyed.control_read(&field(prime(var(0)), "mode")).is_none());
        assert!(a_unkeyed.slot_read(&idx(var(0), vec![ex(ExprKind::Str("buf".into()))])).is_none());
        assert!(a_unkeyed.control_read(&field(idx(var(0), vec![k.clone()]), "mode")).is_none());
        assert!(a_unkeyed.slot_read(&field(tlc_eval(var(0)), "buf")).is_none());

        let a_keyed = make_rec_analysis(Some(&fix_keys));
        assert!(a_keyed.control_read(&field(idx(var(0), vec![k.clone()]), "mode")).is_some_and(|o| o.is_some()));
        assert!(a_keyed
            .slot_read(&field(idx(var(0), vec![k.clone()]), "buf"))
            .is_some_and(|(s, o)| s == Slot::RecordField("buf".into()) && o.is_some()));
        assert!(a_keyed.control_read(&field(var(0), "mode")).is_none());
        assert!(a_keyed.slot_read(&field(idx(prime(var(0)), vec![k.clone()]), "buf")).is_none());
        assert!(a_keyed.slot_read(&idx(idx(var(0), vec![k.clone()]), vec![ex(ExprKind::Str("buf".into()))])).is_none());
        assert!(a_keyed.control_read(&field(tlc_eval(idx(var(0), vec![k])), "mode")).is_none());
    }

    #[test]
    fn classify_action_slot_read_and_unprimed_lookups_preserve_var_prime_wrapper_and_depth_boundaries() {
        let keys = keys_set();
        let k = ex(ExprKind::Local(LocalId(0)));
        let k_primed = prime(var(2));
        let is_proj_var = |v: VarId| v == VarId(1);
        let var_ctrl = Control::Var { var: VarId(0) };

        // Unkeyed and keyed Control::Var (`pc`, `pc'`, `buf[k]`, `buf'[k]`, `(buf[k])'`, `(buf'[k])'`).
        assert_action_slot(classify_action_slot_read(&var_ctrl, None, &is_proj_var, &var(0)), None, false, false, false);
        assert_action_slot(classify_action_slot_read(&var_ctrl, None, &is_proj_var, &prime(var(0))), None, false, true, false);
        assert_action_slot(
            classify_action_slot_read(&var_ctrl, None, &is_proj_var, &prime(var(1))),
            Some(Slot::CompanionVar(VarId(1))),
            false,
            true,
            false,
        );
        assert!(classify_action_slot_read(&var_ctrl, None, &is_proj_var, &var(2)).is_none());
        assert!(classify_action_slot_read(&var_ctrl, None, &is_proj_var, &prime(prime(var(0)))).is_none());
        assert!(classify_action_slot_read(&var_ctrl, None, &is_proj_var, &tlc_eval(var(0))).is_none());

        assert_action_slot(
            classify_action_slot_read(&var_ctrl, Some(&keys), &is_proj_var, &idx(var(0), vec![k.clone()])),
            None,
            true,
            false,
            false,
        );
        assert_action_slot(
            classify_action_slot_read(&var_ctrl, Some(&keys), &is_proj_var, &idx(prime(var(1)), vec![k.clone()])),
            Some(Slot::CompanionVar(VarId(1))),
            true,
            true,
            false,
        );
        assert_action_slot(
            classify_action_slot_read(&var_ctrl, Some(&keys), &is_proj_var, &prime(idx(var(1), vec![k.clone()]))),
            Some(Slot::CompanionVar(VarId(1))),
            true,
            true,
            true,
        );
        assert_action_slot(
            classify_action_slot_read(&var_ctrl, Some(&keys), &is_proj_var, &idx(var(1), vec![k_primed])),
            Some(Slot::CompanionVar(VarId(1))),
            true,
            false,
            false,
        );
        assert!(matches!(
            classify_action_slot_read(&var_ctrl, Some(&keys), &is_proj_var, &prime(idx(prime(var(1)), vec![k.clone()]))),
            Some(ActionRead::Unsupported)
        ));
        assert!(classify_action_slot_read(&var_ctrl, Some(&keys), &is_proj_var, &prime(idx(prime(var(2)), vec![k.clone()]))).is_none());
        for bad in [
            var(0),
            prime(var(0)),
            idx(prime(prime(var(0))), vec![k.clone()]),
            prime(prime(idx(var(0), vec![k.clone()]))),
            idx(var(0), vec![k.clone(), k.clone()]),
            idx(idx(var(0), vec![k.clone()]), vec![k.clone()]),
            field(var(0), "mode"),
            tlc_eval(idx(var(0), vec![k.clone()])),
            idx(tlc_eval(var(0)), vec![k.clone()]),
        ] {
            assert!(classify_action_slot_read(&var_ctrl, Some(&keys), &is_proj_var, &bad).is_none(), "keyed var reject {bad:?}");
        }

        // `control_read` and `slot_read` on keyed companion analysis accept exact unprimed paths only.
        let (domains, phases, fix_keys) = keyed_companion_fixture();
        let a = make_companion_analysis(&domains, &phases, &fix_keys);
        assert!(a.control_read(&idx(var(0), vec![k.clone()])).is_some_and(|o| o.is_some()));
        assert!(a.slot_read(&idx(var(1), vec![k.clone()])).is_some_and(|(s, o)| s == Slot::CompanionVar(VarId(1)) && o.is_some()));
        assert!(a.control_read(&idx(prime(var(0)), vec![k.clone()])).is_none());
        assert!(a.slot_read(&prime(idx(var(1), vec![k.clone()]))).is_none());
        assert!(a.control_read(&tlc_eval(idx(var(0), vec![k.clone()]))).is_none());
        assert!(a.slot_read(&idx(idx(var(1), vec![k.clone()]), vec![k])).is_none());
    }
}

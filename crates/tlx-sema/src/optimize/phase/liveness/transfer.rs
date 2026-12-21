//! Control-variable discovery, companion-variable fixed-point pruning, and
//! per-branch transfer extraction for phase-dependent field liveness.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::{builtins::Builtin as B, hir::*};

use super::super::domain::{self, Atom, Domain, Domains};
use super::super::{binding, mentions_local, mentions_var, mentions_var_where, variable, Branch, CheckSpec};
use super::dataflow::{valid_companion_action, valid_control_action};
use super::{is_singleton_domain, unwrap_init_map_body, Analysis, Control, Slot};

pub(in crate::optimize::phase::liveness) struct Transfer {
    pub(in crate::optimize::phase::liveness) actor: Option<LocalId>,
    pub(in crate::optimize::phase::liveness) writes: BTreeMap<Slot, Expr>,
    pub(in crate::optimize::phase::liveness) target: Option<Atom>,
}

enum CompanionWrite {
    Unchanged,
    Written { actor: Option<LocalId>, rhs: Expr },
}

pub(in crate::optimize::phase::liveness) fn derive_analysis<'a>(
    domains: &'a Domains,
    control: Control,
    phases: &'a BTreeSet<Atom>,
    keys: Option<&'a BTreeSet<Atom>>,
    branches: (&[Branch], &[(Branch, Vec<usize>)]),
    spec: CheckSpec<'_>,
) -> Option<Analysis<'a>> {
    let (initial, step_pos) = branches;
    if initial.is_empty() || step_pos.is_empty() {
        return None;
    }
    match &control {
        Control::RecordField { var, field } => derive_record_field_analysis(domains, *var, field, &control, phases, keys, step_pos, spec),
        Control::Var { var: ctrl } => derive_companion_var_analysis(domains, *ctrl, &control, phases, keys, initial, step_pos, spec),
    }
}

#[allow(clippy::too_many_arguments)] // mirrors derive_analysis parameters split across record vs companion cases
fn derive_record_field_analysis<'a>(
    domains: &'a Domains,
    var: VarId,
    field: &Arc<str>,
    control: &Control,
    phases: &'a BTreeSet<Atom>,
    keys: Option<&'a BTreeSet<Atom>>,
    step_pos: &[(Branch, Vec<usize>)],
    spec: CheckSpec<'_>,
) -> Option<Analysis<'a>> {
    let fields = match &domains.vars[var.idx()] {
        Domain::Record(fs) if keys.is_none() => fs,
        Domain::Function(ks, range) if keys == Some(ks) => {
            let Domain::Record(fs) = &**range else { return None };
            fs
        }
        _ => return None,
    };
    let mut a = Analysis {
        domains,
        control: control.clone(),
        phases,
        keys,
        live: fields.keys().map(|f| (Slot::RecordField(f.clone()), BTreeSet::new())).collect(),
        projected_vars: BTreeSet::from([var]),
        remaining: 100_000,
    };
    a.live.get_mut(&Slot::RecordField(field.clone()))?.extend(phases.iter().cloned());
    a.run_liveness(step_pos, spec)?;
    // Keep singleton-valued fields live in every phase so the emitted
    // Lean `live` table matches the runtime `VIEW` exactly.
    for (f, dom) in fields {
        if is_singleton_domain(dom) {
            if let Some(live) = a.live.get_mut(&Slot::RecordField(f.clone())) {
                live.extend(phases.iter().cloned());
            }
        }
    }
    Some(a)
}

#[allow(clippy::too_many_arguments)] // mirrors derive_analysis parameters split across record vs companion cases
fn derive_companion_var_analysis<'a>(
    domains: &'a Domains,
    ctrl: VarId,
    control: &Control,
    phases: &'a BTreeSet<Atom>,
    keys: Option<&'a BTreeSet<Atom>>,
    initial: &[Branch],
    step_pos: &[(Branch, Vec<usize>)],
    spec: CheckSpec<'_>,
) -> Option<Analysis<'a>> {
    let steps: Vec<Branch> = step_pos.iter().map(|(b, _)| b.clone()).collect();
    // Verify the control variable itself has constant initial phases and valid transfers.
    if !valid_control_init(domains, ctrl, phases, keys, initial)
        || !valid_control_action(domains, ctrl, keys, spec)
        || !steps.iter().all(|b| control_var_transfer(domains, ctrl, phases, keys, b).is_some())
    {
        return None;
    }
    let mut cands: Vec<VarId> = (0..domains.vars.len())
        .filter(|&j| j != ctrl.idx())
        .filter(|&j| match keys {
            None => !is_singleton_domain(&domains.vars[j]),
            Some(ks) => matches!(&domains.vars[j], Domain::Function(k2, r) if k2 == ks && !is_singleton_domain(r)),
        })
        .map(|j| VarId(j as u32))
        .collect();
    if cands.is_empty() {
        return None;
    }
    // Fixed-point pruning: drop any companion variable that fails seed,
    // single-actor transfer/alignment, action check, or turns out live in
    // every phase, moving dropped companions back into retained state C.
    loop {
        if cands.is_empty() {
            return None;
        }
        let mut drop = BTreeSet::new();
        prune_invalid_companion_inits(domains, ctrl, &cands, keys, initial, &mut drop);
        prune_invalid_companion_transfers(domains, control, ctrl, phases, keys, &cands, &steps, &mut drop)?;
        for &v in &cands {
            if !drop.contains(&v) && !valid_companion_action(domains, ctrl, v, keys, spec) {
                drop.insert(v);
            }
        }
        if !drop.is_empty() {
            cands.retain(|v| !drop.contains(v));
            continue;
        }
        let mut a = Analysis {
            domains,
            control: control.clone(),
            phases,
            keys,
            live: cands.iter().map(|&v| (Slot::CompanionVar(v), BTreeSet::new())).collect(),
            projected_vars: cands.iter().copied().collect(),
            remaining: 100_000,
        };
        a.run_liveness(step_pos, spec)?;
        let all_live: BTreeSet<VarId> =
            cands.iter().copied().filter(|v| a.live.get(&Slot::CompanionVar(*v)).is_none_or(|ps| ps.len() >= phases.len())).collect();
        if !all_live.is_empty() {
            cands.retain(|v| !all_live.contains(v));
            continue;
        }
        return Some(a);
    }
}

/// Drop companions that fail Init seed validation (cyclic/self mentions) or
/// appear inside non-binding Init terms or bound domains.
fn prune_invalid_companion_inits(
    domains: &Domains,
    ctrl: VarId,
    cands: &[VarId],
    keys: Option<&BTreeSet<Atom>>,
    initial: &[Branch],
    drop: &mut BTreeSet<VarId>,
) {
    let active_set: BTreeSet<VarId> = cands.iter().copied().chain(std::iter::once(ctrl)).collect();
    for &v in cands {
        if !valid_companion_init(domains, v, keys, initial, &active_set) {
            drop.insert(v);
        }
    }
    for init_b in initial {
        for term in &init_b.terms {
            if let ExprKind::Builtin { op: B::Eq, args } = &*term.kind {
                if args.len() == 2 && variable(&args[0], false).is_some_and(|v| active_set.contains(&v)) {
                    continue;
                }
            }
            if let ExprKind::Builtin { op: B::In, args } = &*term.kind {
                if args.len() == 2 {
                    if let Some(v) = variable(&args[0], false) {
                        if active_set.contains(&v) && domains.belongs(&domains.vars[v.idx()], &args[1]) {
                            continue;
                        }
                    }
                }
            }
            for &v in cands {
                if mentions_var(term, v) {
                    drop.insert(v);
                }
            }
        }
        for bound in &init_b.bounds {
            for &v in cands {
                if mentions_var(&bound.set, v) {
                    drop.insert(v);
                }
            }
        }
    }
}

/// Drop companions that fail Next branch transfer extraction or violate
/// single-actor alignment with the control variable and peer companions.
#[allow(clippy::too_many_arguments)] // passes borrowed candidate/branch context into the companion pruning loop
fn prune_invalid_companion_transfers(
    domains: &Domains,
    control: &Control,
    ctrl: VarId,
    phases: &BTreeSet<Atom>,
    keys: Option<&BTreeSet<Atom>>,
    cands: &[VarId],
    steps: &[Branch],
    drop: &mut BTreeSet<VarId>,
) -> Option<()> {
    for b in steps {
        let (ctrl_actor, _) = control_var_transfer(domains, ctrl, phases, keys, b)?;
        let guard_actor = if ctrl_actor.is_none() && keys.is_some() { find_control_guard_actor(domains, control, keys, b) } else { None };
        let fixed_actor = ctrl_actor.or(guard_actor);
        let mut updating: Vec<(VarId, LocalId)> = Vec::new();
        for &v in cands {
            if drop.contains(&v) {
                continue;
            }
            match companion_var_transfer(domains, v, keys, b) {
                None => {
                    drop.insert(v);
                }
                Some(CompanionWrite::Unchanged) => {}
                Some(CompanionWrite::Written { actor, .. }) => {
                    if let Some(a) = actor {
                        if fixed_actor.is_some_and(|fa| fa != a) {
                            drop.insert(v);
                        } else {
                            updating.push((v, a));
                        }
                    }
                }
            }
        }
        if fixed_actor.is_none() {
            let actors: BTreeSet<LocalId> = updating.iter().map(|(_, a)| *a).collect();
            if actors.len() > 1 {
                for (v, _) in updating {
                    drop.insert(v);
                }
            }
        }
    }
    Some(())
}

/// Ordered control-source candidates eligible for phase-dependent field masking
/// (record field, fixed-domain map-of-records field, fixed-domain control map,
/// and scalar control variable). Single owner shared by the `VIEW` installer
/// (`phase.rs`) and symmetry composition matcher (`liveness/sym.rs`).
pub(in crate::optimize::phase) fn control_candidates(
    domains: &Domains,
    span: Span,
) -> Vec<(Control, &BTreeSet<Atom>, Option<&BTreeSet<Atom>>)> {
    let mut out = Vec::new();
    let eligible_phases = |phases: &BTreeSet<Atom>, min: usize| -> bool {
        (min..=32).contains(&phases.len()) && domain::compatible(phases) && phases.iter().all(|p| domains.atom_expr(p, span).is_some())
    };
    for (i, d) in domains.vars.iter().enumerate() {
        let var = VarId(i as u32);
        match d {
            Domain::Record(fs) if fs.len() <= 32 => {
                for (control, values) in fs {
                    if let Some(phases) = values.atoms() {
                        if eligible_phases(phases, 1) {
                            out.push((Control::RecordField { var, field: control.clone() }, phases, None));
                        }
                    }
                }
            }
            Domain::Function(keys, range) if !keys.is_empty() && keys.len() <= 256 && domain::compatible(keys) => match &**range {
                Domain::Record(fs) if fs.len() <= 32 => {
                    for (control, values) in fs {
                        if let Some(phases) = values.atoms() {
                            if eligible_phases(phases, 1) {
                                out.push((Control::RecordField { var, field: control.clone() }, phases, Some(keys)));
                            }
                        }
                    }
                }
                _ => {
                    if let Some(phases) = range.atoms() {
                        if eligible_phases(phases, 2) {
                            out.push((Control::Var { var }, phases, Some(keys)));
                        }
                    }
                }
            },
            Domain::Atoms(phases) if eligible_phases(phases, 2) => {
                out.push((Control::Var { var }, phases, None));
            }
            _ => {}
        }
    }
    out
}

fn unwrap_singleton_fn_construct<'e>(domains: &Domains, e: &'e Expr, keys: &BTreeSet<Atom>) -> Option<&'e Expr> {
    if keys.len() != 1 {
        return None;
    }
    let ExprKind::FnConstruct { bounds, body } = &*e.kind else { return None };
    let [bound] = bounds.as_slice() else { return None };
    let BoundVars::Many(ids) = &bound.vars else { return None };
    let [id] = ids.as_slice() else { return None };
    if domains.exact_set(&bound.set).as_ref() != Some(keys) || mentions_local(body, *id) {
        return None;
    }
    Some(body)
}

fn valid_control_init(domains: &Domains, ctrl: VarId, phases: &BTreeSet<Atom>, keys: Option<&BTreeSet<Atom>>, initial: &[Branch]) -> bool {
    for b in initial {
        let Some(rhs) = binding(b, ctrl, false) else { return false };
        let body = match keys {
            None => &rhs,
            Some(ks) => {
                let Some((body, k_id)) = unwrap_init_map_body(domains, &rhs, ks) else { return false };
                if mentions_local(body, k_id) {
                    return false;
                }
                body
            }
        };
        let Some(p) = domains.atom_value(body) else { return false };
        if !phases.contains(&p) {
            return false;
        }
    }
    true
}

fn valid_companion_init(domains: &Domains, v: VarId, keys: Option<&BTreeSet<Atom>>, initial: &[Branch], active: &BTreeSet<VarId>) -> bool {
    for b in initial {
        let Some(rhs) = binding(b, v, false) else { return false };
        let body = match keys {
            None => &rhs,
            Some(ks) => {
                let Some((body, _)) = unwrap_init_map_body(domains, &rhs, ks) else { return false };
                body
            }
        };
        if mentions_var_where(body, &mut |v| active.contains(&v)) {
            return false;
        }
    }
    true
}

/// Extract the control variable's transfer `(actor, target_phase)` on a branch.
fn control_var_transfer(
    domains: &Domains,
    ctrl: VarId,
    phases: &BTreeSet<Atom>,
    keys: Option<&BTreeSet<Atom>>,
    branch: &Branch,
) -> Option<(Option<LocalId>, Option<Atom>)> {
    let rhs = binding(branch, ctrl, true)?;
    if variable(&rhs, false) == Some(ctrl) {
        return Some((None, None));
    }
    match keys {
        None => {
            let phase = domains.atom_value(&rhs)?;
            phases.contains(&phase).then_some((None, Some(phase)))
        }
        Some(ks) => {
            if let Some(body) = unwrap_singleton_fn_construct(domains, &rhs, ks) {
                let phase = domains.atom_value(body)?;
                return phases.contains(&phase).then_some((None, Some(phase)));
            }
            let ExprKind::Except { base, updates } = &*rhs.kind else { return None };
            if variable(base, false) != Some(ctrl) || updates.len() != 1 {
                return None;
            }
            let (path, val) = &updates[0];
            let [ExceptKey::Index(args)] = path.as_slice() else { return None };
            let [idx] = args.as_slice() else { return None };
            let ExprKind::Local(actor) = &*idx.kind else { return None };
            let locals = domains.locals(&branch.bounds);
            if !locals.get(actor)?.atoms()?.is_subset(ks) {
                return None;
            }
            let phase = domains.atom_value(val)?;
            phases.contains(&phase).then_some((Some(*actor), Some(phase)))
        }
    }
}

fn companion_var_transfer(domains: &Domains, v: VarId, keys: Option<&BTreeSet<Atom>>, branch: &Branch) -> Option<CompanionWrite> {
    let rhs = binding(branch, v, true)?;
    if variable(&rhs, false) == Some(v) {
        return Some(CompanionWrite::Unchanged);
    }
    match keys {
        None => Some(CompanionWrite::Written { actor: None, rhs }),
        Some(ks) => {
            if let Some(body) = unwrap_singleton_fn_construct(domains, &rhs, ks) {
                return Some(CompanionWrite::Written { actor: None, rhs: body.clone() });
            }
            let ExprKind::Except { base, updates } = &*rhs.kind else { return None };
            if variable(base, false) != Some(v) || updates.is_empty() {
                return None;
            }
            let locals = domains.locals(&branch.bounds);
            if updates.len() == 1 {
                let (path, val) = &updates[0];
                if let [ExceptKey::Index(args)] = path.as_slice() {
                    let [idx] = args.as_slice() else { return None };
                    let ExprKind::Local(actor) = &*idx.kind else { return None };
                    if !locals.get(actor)?.atoms()?.is_subset(ks) {
                        return None;
                    }
                    return Some(CompanionWrite::Written { actor: Some(*actor), rhs: val.clone() });
                }
            }
            // Partial nested update(s) on one actor entry (`[v EXCEPT ![a][j] = e, ...]`),
            // lowered as a full-entry write whose RHS reads `v[a]` so liveness keeps `v`
            // live in the source phase.
            let mut actor: Option<LocalId> = None;
            let mut inner_updates = Vec::with_capacity(updates.len());
            for (path, val) in updates {
                let (first, rest) = path.split_first()?;
                if rest.is_empty() {
                    return None;
                }
                let ExceptKey::Index(args) = first else { return None };
                let [idx] = args.as_slice() else { return None };
                let ExprKind::Local(a) = &*idx.kind else { return None };
                if actor.is_some_and(|old| old != *a) || !locals.get(a)?.atoms()?.is_subset(ks) {
                    return None;
                }
                actor = Some(*a);
                inner_updates.push((rest.to_vec(), val.clone()));
            }
            let a = actor?;
            let entry = Expr::new(
                ExprKind::FnApp { func: Expr::new(ExprKind::Var(v), rhs.span), args: vec![Expr::new(ExprKind::Local(a), rhs.span)] },
                rhs.span,
            );
            let sub_rhs = Expr::new(ExprKind::Except { base: entry, updates: inner_updates }, rhs.span);
            Some(CompanionWrite::Written { actor: Some(a), rhs: sub_rhs })
        }
    }
}

fn find_control_guard_actor(domains: &Domains, control: &Control, keys: Option<&BTreeSet<Atom>>, branch: &Branch) -> Option<LocalId> {
    let ks = keys?;
    let locals = domains.locals(&branch.bounds);
    branch.terms.iter().find_map(|e| {
        let e = match &*e.kind {
            ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => &args[0],
            _ => e,
        };
        let ExprKind::Builtin { op, args } = &*e.kind else { return None };
        if args.len() != 2 {
            return None;
        }
        let check_side = |expr: &Expr| -> Option<LocalId> {
            let actor = match control {
                Control::RecordField { var, field } => {
                    let ExprKind::Field { record, field: f } = &*expr.kind else { return None };
                    if f != field {
                        return None;
                    }
                    let ExprKind::FnApp { func, args } = &*record.kind else { return None };
                    if variable(func, false) != Some(*var) || args.len() != 1 {
                        return None;
                    }
                    let ExprKind::Local(a) = &*args[0].kind else { return None };
                    *a
                }
                Control::Var { var } => {
                    let ExprKind::FnApp { func, args } = &*expr.kind else { return None };
                    if variable(func, false) != Some(*var) || args.len() != 1 {
                        return None;
                    }
                    let ExprKind::Local(a) = &*args[0].kind else { return None };
                    *a
                }
            };
            locals.get(&actor)?.atoms()?.is_subset(ks).then_some(actor)
        };
        if matches!(op, B::Eq | B::Neq) {
            check_side(&args[0]).or_else(|| check_side(&args[1]))
        } else if matches!(op, B::In | B::NotIn) {
            check_side(&args[0])
        } else {
            None
        }
    })
}

impl Analysis<'_> {
    pub(in crate::optimize::phase::liveness) fn transfer_branch(&self, branch: &Branch) -> Option<Transfer> {
        match &self.control {
            Control::RecordField { var, field: ctrl_field } => {
                let rhs = binding(branch, *var, true)?;
                self.transfer_record(*var, ctrl_field, &rhs, branch)
            }
            Control::Var { var: ctrl } => {
                let (ctrl_actor, target) = control_var_transfer(self.domains, *ctrl, self.phases, self.keys, branch)?;
                let mut actor = ctrl_actor.or_else(|| {
                    if self.keys.is_some() {
                        find_control_guard_actor(self.domains, &self.control, self.keys, branch)
                    } else {
                        None
                    }
                });
                let mut writes = BTreeMap::new();
                for slot in self.live.keys() {
                    let Slot::CompanionVar(v) = *slot else { return None };
                    match companion_var_transfer(self.domains, v, self.keys, branch)? {
                        CompanionWrite::Unchanged => {}
                        CompanionWrite::Written { actor: w_actor, rhs } => {
                            if let Some(a) = w_actor {
                                if actor.is_some_and(|old| old != a) {
                                    return None;
                                }
                                actor = Some(a);
                            }
                            writes.insert(Slot::CompanionVar(v), rhs);
                        }
                    }
                }
                Some(Transfer { actor, writes, target })
            }
        }
    }

    fn record_field_write(&self, ctrl_field: &str, field: &Arc<str>, value: &Expr, out: &mut Transfer) -> Option<()> {
        let slot = Slot::RecordField(field.clone());
        if !self.live.contains_key(&slot) || out.writes.insert(slot, value.clone()).is_some() {
            return None;
        }
        if &**field == ctrl_field {
            let phase = self.domains.atom_value(value)?;
            if !self.phases.contains(&phase) {
                return None;
            }
            out.target = Some(phase);
        }
        Some(())
    }

    fn insert_record_fields(&self, ctrl_field: &str, fs: &[(Arc<str>, Expr)], out: &mut Transfer) -> Option<()> {
        if fs.len() != self.live.len() {
            return None;
        }
        for (field, value) in fs {
            self.record_field_write(ctrl_field, field, value, out)?;
        }
        Some(())
    }

    fn transfer_record(&self, var: VarId, ctrl_field: &str, rhs: &Expr, branch: &Branch) -> Option<Transfer> {
        let mut out = Transfer { actor: None, writes: BTreeMap::new(), target: None };
        if variable(rhs, false) == Some(var) {
            // An unchanged map can still have actor-specific guards. Using
            // one referenced actor keeps its phase context; other actors'
            // reads remain conservative in `read`.
            if self.keys.is_some() {
                out.actor = find_control_guard_actor(self.domains, &self.control, self.keys, branch);
            }
            return Some(out);
        }
        if self.keys.is_none() {
            if let ExprKind::Record(fs) = &*rhs.kind {
                self.insert_record_fields(ctrl_field, fs, &mut out)?;
                return Some(out);
            }
        } else if let Some(keys) = self.keys {
            if let Some(body) = unwrap_singleton_fn_construct(self.domains, rhs, keys) {
                let ExprKind::Record(fs) = &*body.kind else { return None };
                out.actor = find_control_guard_actor(self.domains, &self.control, self.keys, branch);
                self.insert_record_fields(ctrl_field, fs, &mut out)?;
                return Some(out);
            }
        }
        let ExprKind::Except { base, updates } = &*rhs.kind else { return None };
        if variable(base, false) != Some(var) {
            return None;
        }
        let locals = self.domains.locals(&branch.bounds);
        for (path, value) in updates {
            match (self.keys, path.as_slice()) {
                (None, [ExceptKey::Field(f)]) => {
                    self.record_field_write(ctrl_field, f, value, &mut out)?;
                }
                (Some(keys), [ExceptKey::Index(args), ExceptKey::Field(f)]) if args.len() == 1 => {
                    let ExprKind::Local(actor) = &*args[0].kind else { return None };
                    if out.actor.is_some_and(|old| old != *actor) {
                        return None;
                    }
                    // An EXCEPT outside the domain does not overwrite anything.
                    if !locals.get(actor)?.atoms()?.is_subset(keys) {
                        return None;
                    }
                    out.actor = Some(*actor);
                    self.record_field_write(ctrl_field, f, value, &mut out)?;
                }
                (Some(keys), [ExceptKey::Index(args)]) if args.len() == 1 => {
                    let ExprKind::Local(actor) = &*args[0].kind else { return None };
                    if out.actor.is_some_and(|old| old != *actor) || !locals.get(actor)?.atoms()?.is_subset(keys) {
                        return None;
                    }
                    out.actor = Some(*actor);
                    match &*value.kind {
                        ExprKind::Record(fs) => {
                            self.insert_record_fields(ctrl_field, fs, &mut out)?;
                        }
                        ExprKind::Except { base: inner_base, updates: inner_updates } if updates.len() == 1 => {
                            // `[m EXCEPT ![actor] = [m[actor] EXCEPT !.f = e, ...]]` (expanded from `@`).
                            let ExprKind::FnApp { func, args: iargs } = &*inner_base.kind else { return None };
                            if variable(func, false) != Some(var)
                                || iargs.len() != 1
                                || !matches!(&*iargs[0].kind, ExprKind::Local(l) if *l == *actor)
                            {
                                return None;
                            }
                            for (ipath, ival) in inner_updates {
                                let [ExceptKey::Field(f)] = ipath.as_slice() else { return None };
                                self.record_field_write(ctrl_field, f, ival, &mut out)?;
                            }
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
        Some(out)
    }
}

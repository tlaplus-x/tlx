//! Connect the inferred phase liveness table to explicit record and companion
//! transfers, plus the shared seed/step extraction, liveness validation, leaf
//! walking, and Lean table-rendering helpers reused by `liveness/sym`.
pub(super) mod leaves;
pub(super) mod output;

use super::super::{binding, mentions_local, variable, Branch};
use super::{Analysis, Atom, Control, ObsContext, Slot, Transfer};
use crate::{builtins::Builtin as B, hir::*};

pub(super) struct Reads {
    pub(super) actor: Vec<bool>,
    pub(super) global: Vec<bool>,
}

impl Reads {
    pub(super) fn new(n: usize) -> Self {
        Self { actor: vec![false; n], global: vec![false; n] }
    }
}

pub(super) trait LivenessCase {
    fn source(&self) -> usize;
    fn target(&self) -> usize;
    fn reads(&self) -> &Reads;
    fn writes_field(&self, f: usize) -> bool;
}

pub(super) struct SeedFieldValue {
    pub(super) expr: Expr,
    pub(super) key_bound: Option<(LocalId, Expr)>,
}

pub(super) struct ExtractedSeed {
    pub(super) phase: usize,
    pub(super) values: Vec<SeedFieldValue>,
}

pub(super) struct StepPhasePlan {
    pub(super) transfer: Transfer,
    pub(super) pairs: Vec<(usize, usize)>,
}

fn unwrap_keyed_fn<'e>(a: &Analysis<'_>, rhs: &'e Expr) -> Option<(&'e Expr, Option<(LocalId, &'e Expr)>)> {
    if let Some(keys) = a.keys {
        let ExprKind::FnConstruct { bounds, body } = &*rhs.kind else { return None };
        let [bound] = bounds.as_slice() else { return None };
        let BoundVars::Many(ids) = &bound.vars else { return None };
        let [id] = ids.as_slice() else { return None };
        if a.domains.exact_set(&bound.set).as_ref() != Some(keys) {
            return None;
        }
        Some((body, Some((*id, &bound.set))))
    } else {
        Some((rhs, None))
    }
}

/// Extract the initial phase index and per-slot seed expressions from one
/// normalized `Init` branch, validating that keyed seeds bind the exact key
/// domain and that no seed value references any managed variable.
pub(super) fn extract_seed(a: &Analysis<'_>, fields: &[Slot], phases: &[Atom], b: &Branch) -> Option<ExtractedSeed> {
    match &a.control {
        Control::RecordField { var, field: ctrl_field } => {
            let rhs = binding(b, *var, false)?;
            let (record, key_bound) = unwrap_keyed_fn(a, &rhs)?;
            let ExprKind::Record(fs) = &*record.kind else { return None };
            if fs.len() != fields.len() + 1 {
                return None;
            }
            let phase = a.domains.atom_value(&fs.iter().find(|(f, _)| f == ctrl_field)?.1)?;
            let phase = phases.iter().position(|p| *p == phase)?;
            let mut values = Vec::with_capacity(fields.len());
            for slot in fields {
                let Slot::RecordField(field) = slot else { return None };
                let value = &fs.iter().find(|(f, _)| f == field)?.1;
                if a.mentions_any_managed(value) {
                    return None;
                }
                values.push(SeedFieldValue { expr: value.clone(), key_bound: key_bound.map(|(id, set)| (id, set.clone())) });
            }
            Some(ExtractedSeed { phase, values })
        }
        Control::Var { var: ctrl } => {
            let ctrl_rhs = binding(b, *ctrl, false)?;
            let (phase_expr, ctrl_key) = unwrap_keyed_fn(a, &ctrl_rhs)?;
            if let Some((id, _)) = ctrl_key {
                if mentions_local(phase_expr, id) {
                    return None;
                }
            }
            let phase = a.domains.atom_value(phase_expr)?;
            let phase = phases.iter().position(|p| *p == phase)?;
            let mut values = Vec::with_capacity(fields.len());
            for slot in fields {
                let Slot::CompanionVar(v) = *slot else { return None };
                let rhs = binding(b, v, false)?;
                let (value, key_bound) = unwrap_keyed_fn(a, &rhs)?;
                if a.mentions_any_managed(value) {
                    return None;
                }
                values.push(SeedFieldValue { expr: value.clone(), key_bound: key_bound.map(|(id, set)| (id, set.clone())) });
            }
            Some(ExtractedSeed { phase, values })
        }
    }
}

/// Extract the branch transfer and allowed `(source_phase, target_phase)` pairs
/// after filtering by explicit phase guards on `b`.
pub(super) fn plan_step_cases(a: &Analysis<'_>, phases: &[Atom], b: &Branch) -> Option<StepPhasePlan> {
    let transfer = a.transfer_branch(b)?;
    let mut allowed = a.phases.clone();
    for term in &b.terms {
        if let Some(ps) = a.guard(term, transfer.actor) {
            allowed.retain(|p| ps.contains(p));
        }
    }
    let mut pairs = Vec::with_capacity(allowed.len());
    for source_atom in allowed {
        let source = phases.iter().position(|p| *p == source_atom)?;
        let target = transfer.target.as_ref().map(|t| phases.iter().position(|p| p == t)).unwrap_or(Some(source))?;
        pairs.push((source, target));
    }
    Some(StepPhasePlan { transfer, pairs })
}

pub(super) fn is_managed_assignment(a: &Analysis<'_>, term: &Expr, primed: bool) -> bool {
    matches!(
        &*term.kind,
        ExprKind::Builtin { op: B::Eq, args }
            if args.len() == 2 && variable(&args[0], primed).is_some_and(|v| a.is_control_or_projected_var(v))
    )
}

/// Validate all four `FieldRule` liveness obligations before emitting Lean.
pub(super) fn validate_liveness<C: LivenessCase>(
    a: &Analysis<'_>,
    fields: &[Slot],
    phases: &[Atom],
    cases: &[C],
    observed: &[Vec<bool>],
) -> Option<()> {
    for (f, slot) in fields.iter().enumerate() {
        let live = &a.live[slot];
        for (p_idx, p) in phases.iter().enumerate() {
            if observed[p_idx][f] && !live.contains(p) {
                return None;
            }
        }
        for c in cases {
            if (c.reads().actor[f] && !live.contains(&phases[c.source()]))
                || (c.reads().global[f] && !phases.iter().all(|p| live.contains(p)))
                || (!c.writes_field(f) && live.contains(&phases[c.target()]) && !live.contains(&phases[c.source()]))
            {
                return None;
            }
        }
    }
    Some(())
}

/// Prepared `FieldRule.Model` stage data shared by standalone `GeneratedField`
/// and sequential multi-stage composition (`GeneratedSequentialProjection`).
pub(in crate::optimize::phase) struct PreparedFieldStage {
    pub(in crate::optimize::phase) body: String,
    pub(in crate::optimize::phase) case_branches: Vec<usize>,
    pub(in crate::optimize::phase) branch_count: usize,
    pub(in crate::optimize::phase) constrained: bool,
}

/// Prepare and validate the `FieldRule.Model` Lean body (inside any namespace
/// that opens `TlxOptimization FieldRule`), returning the source-branch mapping
/// `case_branches` needed by upstream `ErasureRule` / `DerivedStateRule` stages.
pub(in crate::optimize::phase) fn prepare_field_stage(
    a: &Analysis<'_>,
    initial: &[Branch],
    steps: &[Branch],
    spec: super::super::CheckSpec<'_>,
) -> Option<PreparedFieldStage> {
    let fields: Vec<Slot> = a.data_slots();
    let phases: Vec<Atom> = a.phases.iter().cloned().collect();
    let mut e = Emitter { a, fields, phases, atoms: vec![] };
    let seeds = initial.iter().map(|b| e.seed(b)).collect::<Option<Vec<_>>>()?;
    let mut cases = vec![];
    for (i, branch) in steps.iter().enumerate() {
        cases.extend(e.cases(i, branch)?);
        if cases.len() > 128 {
            return None;
        }
    }
    if cases.is_empty() || seeds.is_empty() || e.fields.is_empty() || a.keys.is_some_and(|keys| keys.len() > 256) {
        return None;
    }
    let mut observed = vec![vec![false; e.fields.len()]; e.phases.len()];
    let root_ctx = ObsContext::all(a.phases, a.keys.is_some());
    let observations = spec.invariants.iter().map(|o| e.obs_leaf(o, "observe", &root_ctx, &mut observed)).collect::<Option<Vec<_>>>()?;
    let init_obs = spec.init_props.iter().map(|o| e.obs_leaf(o, "observe", &root_ctx, &mut observed)).collect::<Option<Vec<_>>>()?;
    let constraints = spec.constraints.iter().map(|o| e.obs_leaf(o, "observe", &root_ctx, &mut observed)).collect::<Option<Vec<_>>>()?;
    let action_constraints =
        spec.action_constraints.iter().map(|o| e.action_leaf(o, "actionConstraint", &mut observed)).collect::<Option<Vec<_>>>()?;
    let action_props = spec.action_props.iter().map(|o| e.action_leaf(o, "actionObserve", &mut observed)).collect::<Option<Vec<_>>>()?;
    validate_liveness(a, &e.fields, &e.phases, &cases, &observed)?;
    let case_branches: Vec<usize> = cases.iter().map(|c| c.branch).collect();
    let branch_count = cases.len().max(seeds.len());
    let constrained = spec.is_constrained();
    let body = e.render_body(seeds, cases, observed, observations, init_obs, constraints, action_constraints, action_props, constrained);
    Some(PreparedFieldStage { body, case_branches, branch_count, constrained })
}

pub(super) fn emit(
    a: &Analysis<'_>,
    initial: &[Branch],
    steps: &[Branch],
    spec: super::super::CheckSpec<'_>,
) -> Option<super::super::OpenCert> {
    let stage = prepare_field_stage(a, initial, steps, spec)?;
    let mut out = String::from(include_str!("../../FieldCertificate.lean"));
    out.push_str("\nnamespace TlxOptimization.GeneratedField\nopen TlxOptimization FieldRule\nnoncomputable section\nset_option linter.unusedVariables false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\nattribute [local instance] Classical.propDecidable\n");
    out.push_str(&stage.body);
    Some(super::super::OpenCert::standard(out, "GeneratedField", "State C Key Phase Field V", stage.constrained))
}

struct Emitter<'a, 'd> {
    a: &'a Analysis<'d>,
    fields: Vec<Slot>,
    phases: Vec<Atom>,
    atoms: Vec<String>,
}

struct Case {
    branch: usize,
    actor: Option<LocalId>,
    source: usize,
    target: usize,
    reads: Reads,
    guard: String,
    values: Vec<Option<String>>,
}

impl LivenessCase for Case {
    fn source(&self) -> usize {
        self.source
    }
    fn target(&self) -> usize {
        self.target
    }
    fn reads(&self) -> &Reads {
        &self.reads
    }
    fn writes_field(&self, f: usize) -> bool {
        self.values[f].is_some()
    }
}

struct Seed {
    guard: String,
    phase: usize,
    values: Vec<String>,
}

impl Emitter<'_, '_> {
    fn seed(&mut self, b: &Branch) -> Option<Seed> {
        let extracted = extract_seed(self.a, &self.fields, &self.phases, b)?;
        let mut values = Vec::with_capacity(extracted.values.len());
        for (slot, fv) in self.fields.iter().zip(&extracted.values) {
            let label = match slot {
                Slot::RecordField(field) => format!("Seed field {field}"),
                Slot::CompanionVar(v) => format!("Seed companion {v:?}"),
            };
            let id = self.atoms.len();
            self.atoms.push(format!("{label}: {:#?}\nKey parameter: {:?}", fv.expr, fv.key_bound.as_ref().map(|(k, _)| *k)));
            values.push(format!("(sem.seedValue {id} c choice.2 k)"));
        }
        let mut reads = Reads::new(self.fields.len());
        let guard = self.guard(b, false, None, &mut reads)?;
        Some(Seed { guard, phase: extracted.phase, values })
    }

    fn guard(&mut self, b: &Branch, primed: bool, actor: Option<LocalId>, reads: &mut Reads) -> Option<String> {
        let kind = if primed { "test" } else { "initial" };
        let mut terms = vec![];
        for bound in &b.bounds {
            let BoundVars::Many(ids) = &bound.vars else { return None };
            for id in ids {
                let member = Expr::new(
                    ExprKind::Builtin { op: B::In, args: vec![Expr::new(ExprKind::Local(*id), bound.set.span), bound.set.clone()] },
                    bound.set.span,
                );
                terms.push(self.leaf(&member, kind, actor, reads)?);
            }
        }
        for term in &b.terms {
            // These predicates are the explicit finite source-phase dispatch.
            if primed && self.a.guard(term, actor).is_some() {
                continue;
            }
            if is_managed_assignment(self.a, term, primed) {
                continue;
            }
            let term = if let ExprKind::Builtin { op: B::Unchanged, args } = &*term.kind {
                if !primed || args.len() != 1 {
                    return None;
                }
                Expr::new(ExprKind::Builtin { op: B::Unchanged, args: vec![self.frames(&args[0])?] }, term.span)
            } else {
                term.clone()
            };
            terms.push(self.leaf(&term, kind, actor, reads)?);
        }
        Some(conjunction(&terms))
    }

    fn frames(&self, e: &Expr) -> Option<Expr> {
        let kind = match &*e.kind {
            ExprKind::Var(v) if self.a.is_control_or_projected_var(*v) => ExprKind::Tuple(vec![]),
            ExprKind::Var(_) => return Some(e.clone()),
            ExprKind::Tuple(es) => ExprKind::Tuple(es.iter().map(|e| self.frames(e)).collect::<Option<_>>()?),
            _ => return None,
        };
        Some(Expr::new(kind, e.span))
    }

    fn cases(&mut self, branch: usize, b: &Branch) -> Option<Vec<Case>> {
        let plan = plan_step_cases(self.a, &self.phases, b)?;
        let mut out = Vec::with_capacity(plan.pairs.len());
        for (source, target) in plan.pairs {
            let mut reads = Reads::new(self.fields.len());
            let guard = self.guard(b, true, plan.transfer.actor, &mut reads)?;
            let mut values = Vec::with_capacity(self.fields.len());
            for f in 0..self.fields.len() {
                let value = if let Some(rhs) = plan.transfer.writes.get(&self.fields[f]) {
                    Some(self.leaf(rhs, "value", plan.transfer.actor, &mut reads)?)
                } else {
                    None
                };
                values.push(value);
            }
            out.push(Case { branch, actor: plan.transfer.actor, source, target, reads, guard, values });
        }
        Some(out)
    }
}

fn conjunction(parts: &[String]) -> String {
    if parts.is_empty() {
        "True".into()
    } else {
        format!("({})", parts.join(" ∧ "))
    }
}

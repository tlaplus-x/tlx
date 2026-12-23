//! Transactional pass manager (`propose -> verify -> commit -> invalidate`),
//! scoped `AnalysisManager`, and the built-in export-IR passes
//! (`ConstantState`, `DeadActions`, `CounterSaturation`).

use super::ir::{Comparison, Domain, Model, Predicate, Update};
use super::simplify::SimplifyPredicates;
use super::{verify, Diagnostic};

/// Analyses are scoped to a pipeline invocation. A committed mutation
/// invalidates all cached results; passes cannot claim preservation themselves.
#[derive(Default)]
pub(super) struct AnalysisManager {
    thresholds: Option<Vec<u64>>,
    constants: Option<Vec<usize>>,
}

impl AnalysisManager {
    pub fn constants(&mut self, model: &Model) -> &[usize] {
        self.constants.get_or_insert_with(|| {
            (0..model.variables.len())
                .filter(|&i| {
                    !matches!(model.variables[i].domain, Domain::Interval(_))
                        && model.actions.iter().all(|a| match a.updates[i] {
                            Update::Keep => true,
                            Update::Reset => model.initial[i] == 0,
                            Update::SaturatingIncrement(_) | Update::Increment => false,
                        })
                })
                .collect()
        })
    }

    pub fn thresholds(&mut self, model: &Model) -> &[u64] {
        self.thresholds.get_or_insert_with(|| {
            let mut limits = vec![0; model.variables.len()];
            model.observations(&mut |var, op, value| {
                let boundary =
                    u64::from(value) + u64::from(matches!(op, Comparison::Eq | Comparison::Ne | Comparison::Le | Comparison::Gt));
                limits[var] = limits[var].max(boundary);
            });
            limits
        })
    }

    pub fn invalidate(&mut self) {
        self.thresholds = None;
        self.constants = None;
    }
}

/// Replace observations of inductively constant state by their truth values.
pub(super) struct ConstantState;

impl Pass for ConstantState {
    fn name(&self) -> &'static str {
        "constant-state-propagation/v1"
    }

    fn run(&self, model: &Model, analyses: &mut AnalysisManager) -> Result<Option<Proposal>, Diagnostic> {
        let variables = analyses.constants(model).to_vec();
        let mut result = model.clone();
        let mut values = vec![None; model.variables.len()];
        for &i in &variables {
            values[i] = Some(model.initial[i]);
            result.variables[i].domain = Domain::Constant(model.initial[i]);
            for action in &mut result.actions {
                action.updates[i] = Update::Keep;
            }
        }
        for action in &mut result.actions {
            action.guard = substitute(&action.guard, &values);
        }
        for property in &mut result.properties {
            property.predicate = substitute(&property.predicate, &values);
        }
        Ok((result != *model).then_some(Proposal { model: result, evidence: Evidence::ConstantState { variables } }))
    }
}

fn substitute(predicate: &Predicate, values: &[Option<u32>]) -> Predicate {
    match predicate {
        Predicate::Compare { var, op, value } => match values[*var] {
            Some(n) => Predicate::Bool(op.test(n.into(), (*value).into())),
            None => predicate.clone(),
        },
        Predicate::Bool(_) => predicate.clone(),
        Predicate::Not(p) => Predicate::Not(Box::new(substitute(p, values))),
        Predicate::And(ps) => Predicate::And(ps.iter().map(|p| substitute(p, values)).collect()),
        Predicate::Or(ps) => Predicate::Or(ps.iter().map(|p| substitute(p, values)).collect()),
    }
}

/// Delete actions whose simplified guards are FALSE; retain source order.
pub(super) struct DeadActions;

impl Pass for DeadActions {
    fn name(&self) -> &'static str {
        "dead-action-elimination/v1"
    }

    fn run(&self, model: &Model, _: &mut AnalysisManager) -> Result<Option<Proposal>, Diagnostic> {
        let retained: Vec<_> =
            model.actions.iter().enumerate().filter_map(|(i, a)| (a.guard != Predicate::Bool(false)).then_some(i)).collect();
        if retained.len() == model.actions.len() {
            return Ok(None);
        }
        let mut result = model.clone();
        result.actions = retained.iter().map(|&i| model.actions[i].clone()).collect();
        Ok(Some(Proposal { model: result, evidence: Evidence::DeadActions { retained } }))
    }
}

/// Threshold-counter saturation v1. The verifier owns the proof conditions;
/// this pass only chooses parameters and proposes the rewrite.
pub(super) struct CounterSaturation;

impl Pass for CounterSaturation {
    fn name(&self) -> &'static str {
        "threshold-counter-saturation/v1"
    }

    fn run(&self, model: &Model, analyses: &mut AnalysisManager) -> Result<Option<Proposal>, Diagnostic> {
        if model.variables.iter().all(|v| v.domain != Domain::Natural) {
            return Ok(None);
        }
        let caps: Vec<u32> = analyses
            .thresholds(model)
            .iter()
            .enumerate()
            .map(|(i, &cap)| {
                if let Domain::Constant(value) | Domain::Interval(value) = model.variables[i].domain {
                    return Ok(value);
                }
                u32::try_from(cap)
                    .ok()
                    .filter(|&cap| cap <= i32::MAX as u32)
                    .ok_or_else(|| Diagnostic::new("threshold partition exceeds the generated backend's integer range"))
            })
            .collect::<Result<_, _>>()?;
        let mut result = model.clone();
        for (i, &cap) in caps.iter().enumerate() {
            if model.variables[i].domain != Domain::Natural {
                continue;
            }
            result.variables[i].domain = Domain::Interval(cap);
            result.initial[i] = result.initial[i].min(cap);
            for action in &mut result.actions {
                if action.updates[i] == Update::Increment {
                    action.updates[i] = Update::SaturatingIncrement(cap);
                }
            }
        }
        Ok(Some(Proposal { model: result, evidence: Evidence::CounterSaturation { caps } }))
    }
}

/// A rule-specific certificate, checked against both actual IR versions.
pub(super) enum Evidence {
    CounterSaturation { caps: Vec<u32> },
    ConstantState { variables: Vec<usize> },
    SimplifyPredicates,
    DeadActions { retained: Vec<usize> },
}

pub(super) struct Proposal {
    pub model: Model,
    pub evidence: Evidence,
}

/// New transforms implement this interface and register in the pipeline.
/// A pass never mutates the current model or authorizes its own result.
pub(super) trait Pass {
    fn name(&self) -> &'static str;
    fn run(&self, model: &Model, analyses: &mut AnalysisManager) -> Result<Option<Proposal>, Diagnostic>;
}

pub(super) struct Pipeline {
    stages: Vec<Vec<Box<dyn Pass>>>,
}

impl Default for Pipeline {
    fn default() -> Self {
        Self {
            stages: vec![
                vec![Box::new(ConstantState), Box::new(SimplifyPredicates), Box::new(DeadActions)],
                vec![Box::new(CounterSaturation), Box::new(SimplifyPredicates), Box::new(DeadActions)],
            ],
        }
    }
}

impl Pipeline {
    #[cfg(test)]
    pub fn new(passes: Vec<Box<dyn Pass>>) -> Self {
        Self { stages: vec![passes] }
    }

    pub fn run(&self, mut model: Model) -> Result<(Model, Vec<String>, String), Diagnostic> {
        verify::well_formed(&model)?;
        let mut certificate = super::certify::Builder::new(&model);
        let mut analyses = AnalysisManager::default();
        let mut remarks = Vec::new();
        // Cleanup can expose another constant after deleting an impossible
        // action. Bound convergence so an oscillating future pass cannot hang.
        for stage in &self.stages {
            let mut converged = false;
            for _ in 0..64 {
                let mut changed = false;
                for pass in stage {
                    if let Some(proposal) = pass.run(&model, &mut analyses)? {
                        verify::transformation(&model, &proposal)?;
                        if proposal.model != model {
                            certificate.append(&model, &proposal.model, &proposal.evidence, pass.name());
                            model = proposal.model;
                            analyses.invalidate();
                            changed = true;
                            remarks.push(format!("{}: applicability and rewrite validated", pass.name()));
                        }
                    }
                }
                if !changed {
                    converged = true;
                    break;
                }
            }
            if !converged {
                return Err(Diagnostic::new("optimization stage did not converge within 64 rounds"));
            }
        }
        Ok((model, remarks, certificate.finish()))
    }
}

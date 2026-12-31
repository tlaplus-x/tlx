//! Sweep-line progress-measure synthesis, projection-compatibility filtering,
//! symmetry-context extraction, and runtime evaluation on [`InterpModel`].

use std::sync::Arc;

use tlx_front::cfg::CfgValue;
use tlx_runtime::ModelError;
use tlx_sema::optimize::{synthesize_progress_plan, ProgressPlan, ProgressTerm, SweepLineFilter, SweepLineSymContext};
use tlx_value::{eval_value_progress, ProgressQuery, Sym, SymAtom, Value};

use super::const_oracle::InterpConstOracle;
use super::symmetry_cert::convert_var_layouts_to_sema;
use super::{AppliedReductionStage, SymmetryCertificate};
use crate::model::{behavior, Behavior, InterpModel};

const MAX_EXPLICIT_SWEEPLINE_PERMS: usize = 64;

/// Pre-interned runtime form of [`ProgressTerm`] avoiding repeated string
/// interning and `CfgValue -> Value` conversion on the hot BFS path.
#[derive(Clone, Debug)]
enum CompiledTerm {
    ScalarVar { var: usize },
    RecordField { var: usize, field: Sym },
    MapKey { var: usize, key: Value },
    MapSum { var: usize, depth: u8 },
    MapRecordFieldSum { var: usize, field: Sym, depth: u8 },
    SetCard { var: usize, map_depth: u8 },
    FuncDomCard { var: usize },
}

/// Runtime progress-measure plan shared by [`InterpModel`] and compiled
/// execution (`EncModel`), owning lowered term interning, query dispatch, and
/// `u32::MAX` clamping (`ARCH-02`, `CODE-08`).
#[derive(Clone, Debug)]
pub struct EvalProgressPlan {
    raw: ProgressPlan,
    terms: Vec<CompiledTerm>,
}

impl EvalProgressPlan {
    pub(super) fn from_plan(plan: ProgressPlan) -> Option<Self> {
        let mut terms = Vec::with_capacity(plan.terms.len());
        for t in &plan.terms {
            let ct = match t {
                ProgressTerm::ScalarVar { var } => CompiledTerm::ScalarVar { var: var.idx() },
                ProgressTerm::RecordField { var, field } => CompiledTerm::RecordField { var: var.idx(), field: Sym::new(field) },
                ProgressTerm::MapKey { var, key } => CompiledTerm::MapKey { var: var.idx(), key: cfg_to_value(key)? },
                ProgressTerm::MapSum { var, depth } => CompiledTerm::MapSum { var: var.idx(), depth: *depth },
                ProgressTerm::MapRecordFieldSum { var, field, depth } => {
                    CompiledTerm::MapRecordFieldSum { var: var.idx(), field: Sym::new(field), depth: *depth }
                }
                ProgressTerm::SetCard { var, map_depth } => CompiledTerm::SetCard { var: var.idx(), map_depth: *map_depth },
                ProgressTerm::FuncDomCard { var } => CompiledTerm::FuncDomCard { var: var.idx() },
            };
            terms.push(ct);
        }
        Some(Self { raw: plan, terms })
    }

    pub fn raw(&self) -> &ProgressPlan {
        &self.raw
    }

    /// Evaluate all progress components via `eval_var`, clamping the additive
    /// sum at `u32::MAX` to match `SweepLineCertificate.lean`'s `clampU32`.
    pub fn eval_with<E>(&self, mut eval_var: impl FnMut(usize, ProgressQuery<'_>) -> Result<u64, E>) -> Result<u32, E> {
        const CAP: u64 = u32::MAX as u64;
        let mut total = 0u64;
        for term in &self.terms {
            let (var, query) = match term {
                CompiledTerm::ScalarVar { var } => (*var, ProgressQuery::ScalarInt),
                CompiledTerm::RecordField { var, field } => (*var, ProgressQuery::RecordFieldInt(*field)),
                CompiledTerm::MapKey { var, key } => (*var, ProgressQuery::MapKeyInt(key)),
                CompiledTerm::MapSum { var, depth } => (*var, ProgressQuery::MapIntSum(*depth)),
                CompiledTerm::MapRecordFieldSum { var, field, depth } => (*var, ProgressQuery::MapRecordFieldIntSum(*field, *depth)),
                CompiledTerm::SetCard { var, map_depth } => (*var, ProgressQuery::SetCard(*map_depth)),
                CompiledTerm::FuncDomCard { var } => (*var, ProgressQuery::FuncDomCard),
            };
            let contrib = eval_var(var, query)?;
            total = total.saturating_add(contrib).min(CAP);
        }
        Ok(total as u32)
    }

    pub(in crate::model) fn eval(&self, vals: &[Value]) -> Result<u32, ModelError> {
        self.eval_with(|var, query| {
            let v = vals.get(var).ok_or_else(|| ModelError::new(format!("sweep-line progress variable index {var} out of bounds")))?;
            eval_value_progress(v, query).map_err(ModelError::new)
        })
    }
}

pub(super) fn cfg_to_value(v: &CfgValue) -> Option<Value> {
    match v {
        CfgValue::Int(n) => Some(Value::Int(*n)),
        CfgValue::Bool(b) => Some(Value::Bool(*b)),
        CfgValue::Str(s) => Some(Value::Str(Sym::new(s))),
        CfgValue::ModelValue(s) => Some(Value::ModelValue(Sym::new(s))),
        _ => None,
    }
}

fn sym_atom_to_cfg(atom: SymAtom) -> CfgValue {
    match atom {
        SymAtom::Model(s) => CfgValue::ModelValue(s.as_str().to_owned()),
        SymAtom::Str(s) => CfgValue::Str(s.as_str().to_owned()),
        SymAtom::Int(n) => CfgValue::Int(i64::from(n)),
    }
}

fn perm_to_pairs(perm: &crate::model::symmetry::Perm) -> Option<Vec<(CfgValue, CfgValue)>> {
    let mut pairs = Vec::with_capacity(perm.len());
    for (&k, v) in perm {
        let img = match v {
            Value::ModelValue(s) => CfgValue::ModelValue(s.as_str().to_owned()),
            Value::Str(s) => CfgValue::Str(s.as_str().to_owned()),
            Value::Int(n) => CfgValue::Int(*n),
            _ => return None,
        };
        pairs.push((sym_atom_to_cfg(k), img));
    }
    Some(pairs)
}

impl InterpModel {
    /// Extract the active symmetry group context for orbit-compatible
    /// reductions (`sweep-line-progress` and `stubborn-por`, `CODE-08`).
    pub(super) fn build_sym_context(&self) -> Option<SweepLineSymContext> {
        if self.group.is_empty() {
            return Some(SweepLineSymContext::default());
        }
        let mut ctx = SweepLineSymContext {
            groups: Vec::new(),
            extra_generators: Vec::new(),
            var_layouts: convert_var_layouts_to_sema(self.group.var_layouts()),
        };
        if let Some(factors) = self.group.symmetry_factors() {
            for f in factors {
                if f.len() >= 2 {
                    ctx.groups.push(crate::model::autosym::sym_group_from_atoms(f)?);
                }
            }
            return Some(ctx);
        }
        if let Some((cosets, factors)) = self.group.semi_factorized_symmetry() {
            for f in factors {
                if f.len() >= 2 {
                    ctx.groups.push(crate::model::autosym::sym_group_from_atoms(f)?);
                }
            }
            if cosets.len() > MAX_EXPLICIT_SWEEPLINE_PERMS {
                return None;
            }
            for p in cosets {
                ctx.extra_generators.push(perm_to_pairs(p)?);
            }
            return Some(ctx);
        }
        if let Some(claim) = &self.claim {
            if !claim.gens.is_empty() && claim.gens.len() <= MAX_EXPLICIT_SWEEPLINE_PERMS {
                for p in &claim.gens {
                    ctx.extra_generators.push(perm_to_pairs(p)?);
                }
                return Some(ctx);
            }
        }
        if let Some(spec) = self.group.explicit_spec() {
            if spec.perms.len() > MAX_EXPLICIT_SWEEPLINE_PERMS {
                return None;
            }
            for p in &spec.perms {
                ctx.extra_generators.push(perm_to_pairs(p)?);
            }
            return Some(ctx);
        }
        None
    }

    /// Synthesize, Lean-certify, bounded-probe, and install an orthogonal
    /// zero-regress sweep-line progress measure (`SweepLineCertificate.lean`)
    /// under `-optimize` (`!tlc && !noproject`).
    pub(crate) fn install_sweep_line(&mut self, optimize: bool, tlc: bool, noproject: bool) -> Option<Vec<String>> {
        if !optimize || tlc || noproject {
            return None;
        }
        if self.compatibility
            || !self.live.is_empty()
            || self.needs_representative_order()
            || self.ip.uses_trace()
            || !self.possible.is_empty()
            || !self.postconditions.is_empty()
            || self.alias.is_some()
            || self.ordered_projection().is_some()
            || !self.cfg_constants_allow_symmetry()
            || tlx_value::limits::max_set_size() < tlx_value::limits::DEFAULT_MAX_SET_SIZE
            || crate::model::autosym::has_order_sensitive_effects(self)
        {
            return None;
        }
        let Ok(Behavior::Full { next, within: None, .. }) = behavior(&self.ip, &self.ip.cfg) else {
            return None;
        };

        let sym = self.build_sym_context()?;
        let filter = SweepLineFilter::from_view(self.view.as_ref(), self.view_retains_all());
        let actions = self.confluence_action_inputs().unwrap_or_default();
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        let oracle = InterpConstOracle::new(&self.ip);

        let plan = synthesize_progress_plan(&self.ip.prog, &self.ip.cfg, &self.init, &next, &actions, spec, &sym, &filter, Some(&oracle))?;
        let eval_plan = EvalProgressPlan::from_plan(plan.progress)?;
        if !self.progress_has_multiple_strata(&eval_plan) {
            return None;
        }

        let descriptions = eval_plan.raw().descriptions.clone();
        self.progress_plan = Some(Arc::new(eval_plan));
        let cert = SymmetryCertificate::new(plan.cert_kind, plan.certificate);
        self.push_reduction_stage(AppliedReductionStage::new("sweep-line-progress", descriptions.clone(), None, cert));
        Some(descriptions)
    }
}

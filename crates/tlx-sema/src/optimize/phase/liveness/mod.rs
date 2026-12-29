//! Backward liveness on `(control phase, data slot)` pairs. Reads are roots;
//! an untouched live successor slot makes its predecessor slot live.
//!
//! Supports both record / fixed-domain map-of-records control fields (including
//! whole-record and `EXCEPT ![actor] = [...]` writes) and parallel scalar or
//! fixed-domain companion variables governed by a shared control variable.
//!
//! Responsibilities are organized by domain:
//! - [`transfer`]: control-variable discovery, companion pruning, and branch
//!   transfer extraction;
//! - [`dataflow`]: phase-guard extraction, observation/action read
//!   classification, and backward liveness dataflow;
//! - [`view`]: dead-slot sentinel synthesis and projected `VIEW` HIR building;
//! - [`lean`]: standalone `FieldCertificate` emission and shared validation;
//! - [`sym`]: composed `FieldSymCertificate` emission with equivariant symmetry.

mod dataflow;
pub(super) mod lean;
pub(super) mod sym;
mod transfer;
mod view;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::{hir::*, Program};

use super::domain::{Atom, Domain, Domains};
use super::{Branch, CheckSpec, OpenCert};

use dataflow::{ActionRead, ObsContext, ObsSink};
use transfer::Transfer;
pub(super) use transfer::{control_candidates, derive_analysis};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Control {
    /// Control field inside a record or fixed-domain map-of-records variable.
    RecordField { var: VarId, field: Arc<str> },
    /// Standalone scalar phase variable or fixed-domain phase map variable.
    Var { var: VarId },
}

impl Control {
    pub(super) fn var(&self) -> VarId {
        match self {
            Self::RecordField { var, .. } | Self::Var { var } => *var,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Slot {
    RecordField(Arc<str>),
    CompanionVar(VarId),
}

pub(super) struct Analysis<'a> {
    pub(super) domains: &'a Domains,
    pub(super) control: Control,
    pub(super) phases: &'a BTreeSet<Atom>,
    pub(super) keys: Option<&'a BTreeSet<Atom>>,
    pub(super) live: BTreeMap<Slot, BTreeSet<Atom>>,
    projected_vars: BTreeSet<VarId>,
    remaining: usize,
}

impl Analysis<'_> {
    pub(super) fn data_slots(&self) -> Vec<Slot> {
        match &self.control {
            Control::RecordField { field, .. } => {
                self.live.keys().filter(|s| !matches!(s, Slot::RecordField(f) if f == field)).cloned().collect()
            }
            Control::Var { .. } => self.live.keys().cloned().collect(),
        }
    }

    pub(super) fn is_projected_var(&self, v: VarId) -> bool {
        self.projected_vars.contains(&v)
    }

    pub(super) fn is_control_or_projected_var(&self, v: VarId) -> bool {
        v == self.control.var() || self.is_projected_var(v)
    }

    pub(super) fn slot_domain(&self, slot: &Slot) -> Option<&Domain> {
        match (&self.control, slot) {
            (Control::RecordField { var, .. }, Slot::RecordField(f)) => match &self.domains.vars[var.idx()] {
                Domain::Record(fs) => fs.get(f),
                Domain::Function(_, range) => match &**range {
                    Domain::Record(fs) => fs.get(f),
                    _ => None,
                },
                _ => None,
            },
            (Control::Var { .. }, Slot::CompanionVar(v)) => match (self.keys.is_some(), &self.domains.vars[v.idx()]) {
                (false, d) => Some(d),
                (true, Domain::Function(_, range)) => Some(range),
                _ => None,
            },
            _ => None,
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn derive(
    program: &Program,
    domains: &Domains,
    control: Control,
    phases: &BTreeSet<Atom>,
    keys: Option<&BTreeSet<Atom>>,
    branches: (&[Branch], &[(Branch, Vec<usize>)]),
    spec: CheckSpec<'_>,
    avoid_keys: Option<&BTreeSet<Arc<str>>>,
    avoid_ints: Option<&BTreeSet<i32>>,
) -> Option<(Expr, Vec<String>, OpenCert)> {
    let (initial, step_pos) = branches;
    let a = derive_analysis(domains, control, phases, keys, branches, spec)?;
    let steps: Vec<Branch> = step_pos.iter().map(|(b, _)| b.clone()).collect();
    let (view, fields) = a.view(program, initial, avoid_keys, avoid_ints)?;
    let cert = lean::emit(&a, initial, &steps, spec)?;
    Some((view, fields, cert))
}

fn is_empty_domain(d: &Domain) -> bool {
    match d {
        Domain::Bottom => true,
        Domain::Atoms(a) => a.is_empty(),
        Domain::Record(fs) => fs.values().any(is_empty_domain),
        Domain::Records(rs) => rs.iter().all(|fs| fs.values().any(is_empty_domain)),
        Domain::Function(ks, r) => !ks.is_empty() && is_empty_domain(r),
        _ => false,
    }
}

fn is_singleton_domain(d: &Domain) -> bool {
    match d {
        Domain::Bottom => true,
        Domain::Atoms(a) => a.len() <= 1,
        Domain::Set(elem) | Domain::Seq(elem) => is_empty_domain(elem),
        Domain::Record(fs) => fs.values().all(is_singleton_domain),
        Domain::Records(rs) => rs.is_empty() || (rs.len() == 1 && rs[0].values().all(is_singleton_domain)),
        Domain::Function(ks, r) => ks.is_empty() || is_singleton_domain(r),
        Domain::Top | Domain::Integer(_) | Domain::Mapping(_) => false,
    }
}

fn unwrap_init_map_body<'e>(domains: &Domains, e: &'e Expr, keys: &BTreeSet<Atom>) -> Option<(&'e Expr, LocalId)> {
    let ExprKind::FnConstruct { bounds, body } = &*e.kind else { return None };
    let [bound] = bounds.as_slice() else { return None };
    let BoundVars::Many(ids) = &bound.vars else { return None };
    let [id] = ids.as_slice() else { return None };
    if domains.exact_set(&bound.set).as_ref() != Some(keys) {
        return None;
    }
    Some((body, *id))
}

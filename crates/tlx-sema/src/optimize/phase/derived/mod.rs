//! Inductively determined derived-state projection (`DerivedStateCertificate.lean`).
//!
//! Discovers and inductively proves equations `v = f(C)` (whole variables,
//! keyed maps `v[k] = g(C, k)`, and fixed-schema record fields `r.f = f(C)`)
//! across every `Init` and `Next` branch without trusting user `INVARIANT`s,
//! projects derived coordinates out of the `VIEW` key as an exact bijection on
//! `Reachable` states, and feeds the residual spec into downstream `Erasure`,
//! `PhaseField`, and `OrbitQuotient` stages.

mod analyze;
pub(in crate::optimize::phase) mod emit;
mod simplify;

pub(in crate::optimize::phase) use analyze::{analyze_derived, plan_eliminates_compound_slot};
pub(in crate::optimize::phase) use simplify::rewrite_after_derived;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use tlx_front::cfg::Config;

use crate::{hir::*, Program};

use super::{
    branches_with_if,
    domain::Domains,
    erasure::record_fields::RecordSchema,
    simplify_pure_const_with,
    sym_norm::SymNormalizer,
    sym_totality::{collect_const_info, TotalityChecker},
    CheckSpec, FieldProjection, ProofCertKind, ProofCertificate,
};

/// A single derived coordinate eliminated from the projected `VIEW` key.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::optimize::phase) enum DerivedSlot {
    WholeVar(VarId),
    RecordField(VarId, Arc<str>),
}

impl DerivedSlot {
    pub(in crate::optimize::phase) fn display_name(&self, program: &Program) -> String {
        match self {
            Self::WholeVar(v) => program.vars[v.idx()].name.to_string(),
            Self::RecordField(v, f) => format!("{}.{f}", program.vars[v.idx()].name),
        }
    }
}

/// Core state coordinate referenced by a derived equation `f(C)`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::optimize::phase) enum CoreCoord {
    WholeVar(VarId),
    RecordField(VarId, Arc<str>),
}

/// Pure deterministic derivation function `f(C)`.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) enum DerivedKind {
    /// Whole-variable or record-field equation `slot = expr(C)`.
    Scalar(Expr),
    /// Keyed map equation `v = [key_local \in domain_set |-> body(C, key_local)]`.
    KeyedMap { domain_set: Expr, key_local: LocalId, body: Expr },
}

impl DerivedKind {
    pub(in crate::optimize::phase) fn as_expr(&self) -> Expr {
        match self {
            Self::Scalar(e) => e.clone(),
            Self::KeyedMap { domain_set, key_local, body } => Expr::new(
                ExprKind::FnConstruct {
                    bounds: vec![Bound { vars: BoundVars::Many(vec![*key_local]), set: domain_set.clone() }],
                    body: body.clone(),
                },
                body.span,
            ),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum ScalarStepKind {
    Recompute,
    Frame,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum MapStepKind {
    RecomputeAll,
    FrameAll,
    PointUpdate,
}

#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct DerivedSpecEntry {
    pub(in crate::optimize::phase) slot: DerivedSlot,
    pub(in crate::optimize::phase) kind: DerivedKind,
    pub(in crate::optimize::phase) core_deps: Vec<bool>,
    pub(in crate::optimize::phase) kmap_keyed_deps: Vec<bool>,
    pub(in crate::optimize::phase) kmap_global_deps: Vec<bool>,
    pub(in crate::optimize::phase) scalar_updates: Vec<ScalarStepKind>,
    pub(in crate::optimize::phase) map_updates: Vec<MapStepKind>,
}

impl DerivedSpecEntry {
    /// Whether this derived coordinate depends on at least one dynamic state
    /// coordinate rather than being an unchanged zero-dependency constant.
    pub(in crate::optimize::phase) fn is_state_dependent(&self) -> bool {
        self.core_deps.iter().any(|&b| b) || self.kmap_keyed_deps.iter().any(|&b| b) || self.kmap_global_deps.iter().any(|&b| b)
    }
}

#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct DerivedBranchInfo {
    pub(in crate::optimize::phase) core_writes: Vec<bool>,
    pub(in crate::optimize::phase) kmap_writes_actor: Vec<bool>,
    pub(in crate::optimize::phase) kmap_writes_global: Vec<bool>,
}

/// Complete certified inductive derived-state plan over normalized branches.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct DerivedPlan {
    pub(in crate::optimize::phase) schemas: BTreeMap<VarId, RecordSchema>,
    pub(in crate::optimize::phase) core_coords: Vec<CoreCoord>,
    pub(in crate::optimize::phase) kmap_vars: Vec<VarId>,
    pub(in crate::optimize::phase) scalar_entries: Vec<DerivedSpecEntry>,
    pub(in crate::optimize::phase) map_entries: Vec<DerivedSpecEntry>,
    pub(in crate::optimize::phase) branches: Vec<DerivedBranchInfo>,
    /// Whole variables completely eliminated (directly or because every field of a fixed record was derived).
    pub(in crate::optimize::phase) derived_whole_vars: BTreeSet<VarId>,
    /// Fixed-schema records with a strict subset of fields derived: `(full_schema, derived_fields)`.
    pub(in crate::optimize::phase) partial_records: BTreeMap<VarId, (BTreeSet<Arc<str>>, BTreeSet<Arc<str>>)>,
}

impl DerivedPlan {
    pub(in crate::optimize::phase) fn is_empty(&self) -> bool {
        self.scalar_entries.is_empty() && self.map_entries.is_empty()
    }

    pub(in crate::optimize::phase) fn field_labels(&self, program: &Program) -> Vec<String> {
        let mut labels: Vec<String> =
            self.scalar_entries.iter().chain(self.map_entries.iter()).map(|e| e.slot.display_name(program)).collect();
        labels.sort();
        labels.dedup();
        labels
    }

    /// Build the projected `VIEW` tuple omitting `derived_whole_vars` and
    /// narrowing `partial_records` to their retained fields.
    pub(in crate::optimize::phase) fn build_view(&self, program: &Program, span: Span) -> Expr {
        let retained = program
            .vars
            .iter()
            .enumerate()
            .filter(|(i, _)| !self.derived_whole_vars.contains(&VarId(*i as u32)))
            .map(|(i, v)| {
                let vid = VarId(i as u32);
                if let Some((schema, derived_fs)) = self.partial_records.get(&vid) {
                    let entries = schema
                        .iter()
                        .filter(|f| !derived_fs.contains(*f))
                        .map(|f| {
                            (
                                f.clone(),
                                Expr::new(ExprKind::Field { record: Expr::new(ExprKind::Var(vid), v.span), field: f.clone() }, v.span),
                            )
                        })
                        .collect();
                    Expr::new(ExprKind::Record(entries), v.span)
                } else {
                    Expr::new(ExprKind::Var(vid), v.span)
                }
            })
            .collect();
        Expr::new(ExprKind::Tuple(retained), span)
    }
}

/// Synthesize a standalone `DerivedStateCertificate.lean` projection when at
/// least one compound/heap-allocated derived variable or fixed-schema record
/// field is proved inductively determined across `Init` and `Next`.
pub fn derived_projection_with_spec_avoiding(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    avoid_str_keys: &BTreeSet<Arc<str>>,
) -> Option<FieldProjection> {
    if !super::cfg_constants_supported(program, cfg) {
        return None;
    }
    let const_info = collect_const_info(program, cfg);
    let mut expand = SymNormalizer::for_erasure_with_config(program, cfg);
    let init_norm = simplify_pure_const_with(&expand.normalize(init)?, &const_info);
    let next_norm = simplify_pure_const_with(&expand.normalize(next)?, &const_info);
    let norm = spec.try_map(|e| expand.normalize(e).map(|x| simplify_pure_const_with(&x, &const_info)))?;
    let norm_spec = norm.as_spec();
    let initial = branches_with_if(&init_norm)?;
    let steps = branches_with_if(&next_norm)?;
    if initial.is_empty() || steps.is_empty() {
        return None;
    }

    let empty_keys = super::equiv_sym::MovedKeys::default();
    let totality = TotalityChecker::with_const_info(program, &[], &empty_keys, const_info.clone(), &init_norm, &next_norm, None);
    if spec.is_constrained() && !super::erasure::constrained_observations_total(&totality, norm_spec) {
        return None;
    }

    let plan = analyze_derived(
        program,
        &initial,
        &steps,
        norm_spec,
        &const_info,
        expand.opaque_vars_cache(),
        &totality,
        avoid_str_keys,
        &BTreeSet::new(),
    )?;
    let domains = Domains::infer(program, cfg, &initial, &steps);
    if !plan_eliminates_compound_slot(&plan, domains.as_ref()) {
        return None;
    }
    let open = emit::emit_standalone(program, &plan, &initial, &steps, norm_spec)?;
    let certificate = expand.attach_const_subst(open)?;
    let view = plan.build_view(program, init.span);
    let fields = plan.field_labels(program);
    Some(FieldProjection {
        view,
        fields,
        certificate: ProofCertificate::new(ProofCertKind::DerivedState, certificate),
        ordered: None,
        mathematical_counter_arithmetic: false,
        view_layout: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run_derived(source: &str, cfg_src: &str) -> Option<FieldProjection> {
        let dir = tlx_testkit::TempDir::with_spec("derived-state", source, cfg_src);
        let mut program = Program::load(&dir.join("Derived.tla"), &[]).unwrap();
        program.resolve_all_root();
        let cfg = if cfg_src.is_empty() { Config::default() } else { tlx_front::cfg::parse_cfg(cfg_src).unwrap() };
        let expr = |name: &str| {
            let def = program.defs.iter().find(|d| &*d.name == name).unwrap();
            let DefKind::Op(e) = &def.kind else { panic!() };
            e.clone()
        };
        let invs = [expr("Inv")];
        derived_projection_with_spec_avoiding(
            &program,
            &cfg,
            &expr("Init"),
            &expr("Next"),
            CheckSpec::invariants_only(&invs),
            &BTreeSet::new(),
        )
    }

    const CACHED_QUORUM_SPEC: &str = r#"---- MODULE Derived ----
EXTENDS Naturals, FiniteSets
CONSTANT Node
VARIABLES votes, cfg, cachedQuorum
IsQuorum(S, C) == 2 * Cardinality(S) > Cardinality(C)
Init ==
    /\ votes = [n \in Node |-> {}]
    /\ cfg = [n \in Node |-> Node]
    /\ cachedQuorum = [n \in Node |-> FALSE]
Vote(n, m) ==
    /\ votes' = [votes EXCEPT ![n] = votes[n] \cup {m}]
    /\ cfg' = cfg
    /\ cachedQuorum' = [cachedQuorum EXCEPT ![n] = IsQuorum(votes'[n], cfg[n])]
Reconfig(n, C) ==
    /\ UNCHANGED votes
    /\ cfg' = [cfg EXCEPT ![n] = C]
    /\ cachedQuorum' = [cachedQuorum EXCEPT ![n] = IsQuorum(votes[n], C)]
Restart ==
    /\ votes' = [n \in Node |-> {}]
    /\ UNCHANGED cfg
    /\ cachedQuorum' = [n \in Node |-> IsQuorum({}, cfg[n])]
Next ==
    \/ (\E n \in Node, m \in Node : Vote(n, m))
    \/ (\E n \in Node, C \in SUBSET Node : Reconfig(n, C))
    \/ Restart
Inv == \A n \in Node : cachedQuorum[n] = IsQuorum(votes[n], cfg[n])
===="#;

    #[test]
    fn cached_quorum_certifies_and_forgetting_restart_refuses() {
        let cfg = "CONSTANT Node = {n1, n2, n3}\n";
        let proj = run_derived(CACHED_QUORUM_SPEC, cfg).expect("cachedQuorum should certify");
        assert_eq!(proj.fields, ["cachedQuorum"]);
        assert_eq!(proj.certificate.kind, ProofCertKind::DerivedState);
        assert!(proj.certificate.lean.contains("GeneratedDerivedState"));
        assert!(proj.certificate.lean.contains(".pointUpdate"));

        // Negative: Restart forgets to update cachedQuorum -> MUST refuse even though Inv still claims equality!
        let bad = CACHED_QUORUM_SPEC.replace("cachedQuorum' = [n \\in Node |-> IsQuorum({}, cfg[n])]", "UNCHANGED cachedQuorum");
        assert!(run_derived(&bad, cfg).is_none(), "stale Restart branch must refuse");
    }

    #[test]
    fn syntactic_perturbations_certify_uniformly() {
        // 2-node config, reordered conjuncts/disjuncts, swapped `=` sides in Inv and Init.
        let perturbed = r#"---- MODULE Derived ----
EXTENDS Naturals, FiniteSets
CONSTANT Node
VARIABLES votes, cfg, cachedQuorum
IsQuorum(S, C) == 2 * Cardinality(S) > Cardinality(C)
Init ==
    /\ [n \in Node |-> FALSE] = cachedQuorum
    /\ cfg = [n \in Node |-> Node]
    /\ votes = [n \in Node |-> {}]
Restart ==
    /\ cachedQuorum' = [n \in Node |-> FALSE]
    /\ UNCHANGED cfg
    /\ votes' = [n \in Node |-> {}]
Reconfig(n, C) ==
    /\ cachedQuorum' = [cachedQuorum EXCEPT ![n] = IsQuorum(votes[n], C)]
    /\ cfg' = [cfg EXCEPT ![n] = C]
    /\ UNCHANGED votes
Vote(n, m) ==
    /\ cachedQuorum' = [cachedQuorum EXCEPT ![n] = IsQuorum(votes[n] \cup {m}, cfg[n])]
    /\ UNCHANGED cfg
    /\ votes' = [votes EXCEPT ![n] = votes[n] \cup {m}]
Next ==
    \/ Restart
    \/ (\E n \in Node, C \in SUBSET Node : Reconfig(n, C))
    \/ (\E n \in Node, m \in Node : Vote(n, m))
Inv == \A n \in Node : IsQuorum(votes[n], cfg[n]) = cachedQuorum[n]
===="#;
        let proj = run_derived(perturbed, "CONSTANT Node = {n1, n2}\n").expect("perturbed spec should certify");
        assert_eq!(proj.fields, ["cachedQuorum"]);
    }

    #[test]
    fn constant_cfg_and_cached_quorum_both_eliminate_together() {
        // When `cfg` is constant `[n \in Node |-> Node]`, BOTH `cfg` and `cachedQuorum` are derived!
        let spec = r#"---- MODULE Derived ----
EXTENDS Naturals, FiniteSets
CONSTANT Node
VARIABLES votes, cfg, cachedQuorum
IsQuorum(S, C) == 2 * Cardinality(S) > Cardinality(C)
Init ==
    /\ votes = [n \in Node |-> {}]
    /\ cfg = [n \in Node |-> Node]
    /\ cachedQuorum = [n \in Node |-> FALSE]
Vote(n, m) ==
    /\ votes' = [votes EXCEPT ![n] = votes[n] \cup {m}]
    /\ UNCHANGED cfg
    /\ cachedQuorum' = [cachedQuorum EXCEPT ![n] = IsQuorum(votes'[n], cfg[n])]
Next == \E n \in Node, m \in Node : Vote(n, m)
Inv == \A n \in Node : cachedQuorum[n] = IsQuorum(votes[n], cfg[n])
===="#;
        let proj = run_derived(spec, "CONSTANT Node = {n1, n2, n3}\n").expect("both cfg and cachedQuorum should certify");
        assert_eq!(proj.fields, ["cachedQuorum", "cfg"]);
    }

    #[test]
    fn constant_record_field_derives_and_scalar_only_does_not_install_standalone() {
        let rec_spec = r#"---- MODULE Derived ----
EXTENDS Naturals
VARIABLES x, recorder
Init == x = 0 /\ recorder = [nTimeout |-> 0, pc |-> "init", maxEpoch |-> 0]
Next ==
    /\ x' = 1 - x
    /\ recorder' = [recorder EXCEPT !.pc = "step", !.maxEpoch = x]
Inv == x \in {0, 1} /\ recorder.nTimeout = 0
===="#;
        let proj = run_derived(rec_spec, "").expect("derived record field should certify");
        assert_eq!(proj.fields, ["recorder.nTimeout"]);

        // Pure scalar constant variable does NOT install standalone (no compound slot eliminated).
        let scalar_only = r#"---- MODULE Derived ----
EXTENDS Naturals
VARIABLES x, k
Init == x = 0 /\ k = 0
Next == x' = 1 - x /\ UNCHANGED k
Inv == x \in {0, 1} /\ k = 0
===="#;
        assert!(run_derived(scalar_only, "").is_none(), "pure scalar-only derived var must not install standalone");
    }
}

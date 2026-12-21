//! Connected certificates for deleting unobserved variables and unobserved
//! fields of fixed-schema record variables with proved-total pure deterministic
//! updates over structured TLA+ values.

mod emit;
pub(in crate::optimize::phase) mod record_fields;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use tlx_front::cfg::Config;

use super::{
    branches_with_if, collect_unchanged_vars, mentions_phase_var, mentions_var, ordinary_unchanged,
    sym_norm::SymNormalizer,
    sym_totality::{collect_const_info, CheckEnv, TotalityChecker},
    unchanged, variable, Branch, CheckSpec, FieldProjection,
};
use crate::{builtins::Builtin as B, hir::*, Program};
use emit::Emitter;
use record_fields::{
    branch_record_binding, discover_fixed_record_schemas, extract_var_field_read, simplify_pure_const, FieldLivenessGraph,
    PartialRecordPlan, ReadCoord, RecordBranchBinding,
};

/// Single deterministic binding of an omitted variable on one normalized branch.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) enum HiddenBinding {
    /// Deterministic `v = rhs` (`!primed`) or `v' = rhs` (`primed`) at `term_idx`,
    /// guaranteed to contain no primed reads inside `rhs`.
    Assign { term_idx: usize, rhs: Expr },
    /// Frame `UNCHANGED` covering `v` (only valid when `primed == true`).
    Unchanged,
}

/// Extract the unique deterministic binding of `v` on `branch`, rejecting
/// missing bindings, multi-bindings (`UNCHANGED v /\ v' = e`), reversed
/// equalities (`e = v'`), non-deterministic `v' \in S` / `v' \subseteq S`,
/// and primed reads inside `rhs`.
pub(in crate::optimize::phase) fn branch_hidden_binding(branch: &Branch, v: VarId, primed: bool) -> Option<HiddenBinding> {
    let mut count = 0usize;
    let mut found = None;
    for (idx, term) in branch.terms.iter().enumerate() {
        match &*term.kind {
            ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
                if variable(&args[0], primed) == Some(v) {
                    count += 1;
                    found = Some(HiddenBinding::Assign { term_idx: idx, rhs: args[1].clone() });
                } else if variable(&args[1], primed) == Some(v) {
                    return None;
                }
            }
            ExprKind::Builtin { op: B::In | B::SubsetEq, args } if args.len() == 2 => {
                if variable(&args[0], primed) == Some(v) {
                    return None;
                }
            }
            ExprKind::Builtin { op: B::Unchanged, args } if primed && args.len() == 1 => {
                let n = unchanged(&args[0], v);
                if n > 0 {
                    count += n;
                    found = Some(HiddenBinding::Unchanged);
                }
            }
            _ => {}
        }
    }
    if count != 1 {
        return None;
    }
    let binding = found?;
    if let HiddenBinding::Assign { ref rhs, .. } = binding {
        if mentions_phase_var(rhs, true) {
            return None;
        }
    }
    Some(binding)
}

pub fn unobserved_projection(program: &Program, init: &Expr, next: &Expr, observations: &[Expr]) -> Option<FieldProjection> {
    unobserved_projection_with_spec(program, &Config::default(), init, next, CheckSpec::invariants_only(observations))
}

pub fn unobserved_projection_with_spec(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
) -> Option<FieldProjection> {
    unobserved_projection_with_spec_avoiding(program, cfg, init, next, spec, &BTreeSet::new())
}

/// Derive a connected `ErasureRule` projection while refusing to partially
/// erase any fixed-schema record variable whose schema contains a string field
/// name moved by an active symmetry group (`avoid_str_keys`).
pub fn unobserved_projection_with_spec_avoiding(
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
    let mut expand = SymNormalizer::for_erasure_with_config(program, cfg);
    let init_norm = simplify_pure_const(&expand.normalize(init)?);
    let next_norm = simplify_pure_const(&expand.normalize(next)?);
    let norm = spec.try_map(|e| expand.normalize(e).map(|x| simplify_pure_const(&x)))?;
    let norm_spec = norm.as_spec();
    let initial = branches_with_if(&init_norm)?;
    let steps = branches_with_if(&next_norm)?;
    if initial.is_empty() || steps.is_empty() {
        return None;
    }

    let const_info = collect_const_info(program, cfg);
    let empty_keys = super::equiv_sym::MovedKeys::default();
    let totality = TotalityChecker::with_const_info(program, &[], &empty_keys, const_info, &init_norm, &next_norm, None);
    if spec.is_constrained() && !constrained_observations_total(&totality, norm_spec) {
        return None;
    }

    let mut schemas = discover_fixed_record_schemas(program, &initial, &steps);
    if !avoid_str_keys.is_empty() {
        schemas.retain(|_, fields| fields.iter().all(|f| !avoid_str_keys.contains(f)));
    }
    let all_obs: Vec<Expr> = norm_spec.all_exprs().cloned().collect();
    let graph = FieldLivenessGraph::build(program, &initial, &steps, &all_obs, schemas.clone(), expand.opaque_vars_cache())?;

    // Iteratively prune any uncertifiable candidate variable or record field
    // and re-close the live cone so one uncertifiable coordinate never blocks
    // erasing genuinely certifiable dead variables or fields.
    let mut forced_live: BTreeSet<ReadCoord> = BTreeSet::new();
    let (omitted_whole, partial) = loop {
        let (dead_whole, dead_partial) = graph.dead_plan(&forced_live);
        if dead_whole.is_empty() && dead_partial.is_empty() {
            return None;
        }
        let mut pruned_any = false;
        for &v in &dead_whole {
            if let Some(schema) = schemas.get(&v) {
                // Validate fixed-schema all-dead records per field so schema-only
                // `DOMAIN v` reads and retained-prime `u'` reads are handled
                // uniformly; prune only failing fields so certifiable fields survive.
                for f in schema {
                    if !record_field_certifiable(&totality, v, schema, f, &dead_whole, &dead_partial, &initial, &steps) {
                        forced_live.insert(ReadCoord::Field(v, f.clone()));
                        pruned_any = true;
                    }
                }
            } else if !whole_var_certifiable(&totality, v, &dead_whole, &dead_partial, &initial, &steps) {
                forced_live.insert(ReadCoord::Whole(v));
                pruned_any = true;
            }
        }
        for (&v, plan) in &dead_partial {
            for f in &plan.dead_fields {
                if !record_field_certifiable(&totality, v, &plan.schema, f, &dead_whole, &dead_partial, &initial, &steps) {
                    forced_live.insert(ReadCoord::Field(v, f.clone()));
                    pruned_any = true;
                }
            }
        }
        if !pruned_any {
            break (dead_whole, dead_partial);
        }
    };

    let mut emitter = Emitter::new(program, &omitted_whole, &partial, &schemas, expand.opaque_vars_cache());
    let certificate = expand.attach_const_subst(emitter.emit(&initial, &steps, norm_spec)?)?;
    let view = build_erasure_view(program, &omitted_whole, &partial, init.span);
    let mut fields = Vec::new();
    for &v in &omitted_whole {
        fields.push(program.vars[v.idx()].name.to_string());
    }
    for (&v, plan) in &partial {
        for f in &plan.dead_fields {
            fields.push(format!("{}.{f}", program.vars[v.idx()].name));
        }
    }
    Some(FieldProjection {
        view,
        fields,
        certificate: Some(certificate),
        cert_kind: Some(super::ProofCertKind::Erasure),
        ordered: None,
        mathematical_counter_arithmetic: false,
    })
}

fn build_erasure_view(program: &Program, omitted_whole: &[VarId], partial: &BTreeMap<VarId, PartialRecordPlan>, span: Span) -> Expr {
    let retained = program
        .vars
        .iter()
        .enumerate()
        .filter(|(i, _)| !omitted_whole.contains(&VarId(*i as u32)))
        .map(|(i, v)| {
            let vid = VarId(i as u32);
            if let Some(plan) = partial.get(&vid) {
                let entries = plan
                    .live_fields
                    .iter()
                    .map(|f| {
                        (f.clone(), Expr::new(ExprKind::Field { record: Expr::new(ExprKind::Var(vid), v.span), field: f.clone() }, v.span))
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

fn constrained_observations_total(totality: &TotalityChecker<'_>, spec: CheckSpec<'_>) -> bool {
    let obs_env = CheckEnv::default();
    for obs in spec.init_props.iter().chain(spec.constraints.iter()) {
        if !totality.check_form_total(obs, false, false, &obs_env) {
            return false;
        }
    }
    for act in spec.action_constraints.iter().chain(spec.action_props.iter()) {
        if !totality.check_form_total(act, true, false, &obs_env) {
            return false;
        }
    }
    true
}

/// Verify that whole candidate omitted variable `v` is single-bound, pure,
/// total, 32-bit overflow-free, and unreferenced by retained terms/bounds on
/// every `Init` and `Next` branch.
fn whole_var_certifiable(
    totality: &TotalityChecker<'_>,
    v: VarId,
    omitted_whole: &[VarId],
    partial: &BTreeMap<VarId, PartialRecordPlan>,
    initial: &[Branch],
    steps: &[Branch],
) -> bool {
    for (branches, primed) in [(initial, false), (steps, true)] {
        for b in branches {
            let Some(bind) = branch_hidden_binding(b, v, primed) else {
                return false;
            };
            if b.bounds.iter().any(|bnd| mentions_var(&bnd.set, v)) {
                return false;
            }
            for term in &b.terms {
                match &*term.kind {
                    ExprKind::Builtin { op: B::Eq, args }
                        if args.len() == 2 && variable(&args[0], primed).is_some_and(|u| omitted_whole.contains(&u)) => {}
                    ExprKind::Builtin { op: B::Unchanged, args } if primed && args.len() == 1 => {
                        if mentions_var(&args[0], v) && !ordinary_unchanged(&args[0]) {
                            return false;
                        }
                    }
                    _ => {
                        if mentions_var(term, v) {
                            return false;
                        }
                    }
                }
            }
            if let HiddenBinding::Assign { term_idx, rhs } = bind {
                if !check_hidden_term_total(totality, b, term_idx, &rhs, primed, false, false, omitted_whole, partial) {
                    return false;
                }
            }
        }
    }
    true
}

/// Verify that candidate dead field `(v, field)` of fixed-schema record `v`
/// has a proved-total, 32-bit overflow-free pure RHS on every `Init` and `Next`
/// branch (including direct copies of proven fixed-schema fields and
/// deterministic reads of earlier-bound retained primed variables `u'`).
#[allow(clippy::too_many_arguments)]
pub(in crate::optimize::phase) fn record_field_certifiable(
    totality: &TotalityChecker<'_>,
    v: VarId,
    schema: &BTreeSet<Arc<str>>,
    field: &str,
    omitted_whole: &[VarId],
    partial: &BTreeMap<VarId, PartialRecordPlan>,
    initial: &[Branch],
    steps: &[Branch],
) -> bool {
    for (branches, primed) in [(initial, false), (steps, true)] {
        for b in branches {
            let Some(bind) = branch_record_binding(b, v, schema, primed) else {
                return false;
            };
            let RecordBranchBinding::Assign { term_idx, decomposed } = bind else {
                continue;
            };
            let Some(rhs) = decomposed.fields.get(field) else {
                return false;
            };
            // Any shadowed expression (overwritten by `@@` or sequential `EXCEPT`)
            // and any branch condition (`IF` / `CASE`) whose live arms collapsed
            // are still evaluated eagerly in concrete `Next`, so they must be
            // proved total before narrowing `v`'s assignment.
            for sh in &decomposed.shadowed {
                if !check_hidden_term_total(totality, b, term_idx, sh, primed, primed, false, omitted_whole, partial) {
                    return false;
                }
            }
            for cond in &decomposed.conds {
                if !check_hidden_term_total(totality, b, term_idx, cond, primed, primed, true, omitted_whole, partial) {
                    return false;
                }
            }
            // Direct read of a proven fixed-schema field on `v` in `Next`
            // (e.g. `recorder["maxEpoch"]` on unchanged actions) is always total.
            if primed {
                if let Some((u, ref f)) = extract_var_field_read(rhs) {
                    if u == v && schema.contains(f) {
                        continue;
                    }
                }
            }
            if !check_hidden_term_total(totality, b, term_idx, rhs, primed, primed, false, omitted_whole, partial) {
                return false;
            }
        }
    }
    true
}

/// Collect all primed state variables read inside `e`.
fn collect_primed_reads(e: &Expr, in_prime: bool, out: &mut BTreeSet<VarId>) {
    match &*e.kind {
        ExprKind::Var(v) if in_prime => {
            out.insert(*v);
        }
        ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => {
            collect_primed_reads(&args[0], true, out);
        }
        ExprKind::Builtin { op: B::Unchanged | B::Enabled, .. } => {}
        _ => crate::visit::children(e, &mut |c| collect_primed_reads(c, in_prime, out)),
    }
}

/// Verify totality and `i32` overflow freedom of a hidden variable/field RHS
/// (or boolean `IF`/`CASE` condition when `is_form` is true) at `term_idx`
/// within `branch`, respecting TLC's left-to-right short-circuiting evaluation
/// order (only preceding guards/bindings in `branch.terms[..term_idx]` are
/// available as facts/bound variables).
#[allow(clippy::too_many_arguments)]
fn check_hidden_term_total(
    totality: &TotalityChecker<'_>,
    branch: &Branch,
    term_idx: usize,
    rhs: &Expr,
    primed: bool,
    allow_retained_prime: bool,
    is_form: bool,
    omitted_whole: &[VarId],
    partial: &BTreeMap<VarId, PartialRecordPlan>,
) -> bool {
    let has_primed = mentions_phase_var(rhs, true);
    if has_primed && !allow_retained_prime {
        return false;
    }
    if has_primed {
        // Every primed variable read by a hidden field RHS must be a fully
        // retained coordinate (never whole-omitted or partially erased) so
        // `update : C -> C -> W -> H -> H` reads it purely from successor `d : C`.
        let mut primed_vars = BTreeSet::new();
        collect_primed_reads(rhs, false, &mut primed_vars);
        if primed_vars.iter().any(|u| omitted_whole.contains(u) || partial.contains_key(u)) {
            return false;
        }
    }
    let mut env = if primed {
        if has_primed {
            CheckEnv::with_var_tracking(true)
        } else {
            CheckEnv::default()
        }
    } else {
        CheckEnv::with_var_tracking(false)
    };
    if totality.bind_branch_bounds(&branch.bounds, &mut env).is_none() {
        return false;
    }
    let mut unch_buf = Vec::new();
    for term in &branch.terms[..term_idx] {
        if !primed {
            match &*term.kind {
                ExprKind::Builtin { op: B::Eq | B::In, args } if args.len() == 2 => {
                    if let Some(u) = variable(&args[0], false) {
                        env.mark_var_bound(u);
                    }
                }
                _ => {}
            }
            totality.apply_positive_fact(term, false, &mut env);
        } else if !mentions_phase_var(term, true) {
            totality.apply_positive_fact(term, false, &mut env);
        } else if has_primed {
            match &*term.kind {
                ExprKind::Builtin { op: B::Eq | B::In, args } if args.len() == 2 => {
                    if let Some(u) = variable(&args[0], true) {
                        env.mark_var_bound(u);
                    }
                }
                ExprKind::Builtin { op: B::Unchanged, args } if args.len() == 1 && ordinary_unchanged(&args[0]) => {
                    unch_buf.clear();
                    collect_unchanged_vars(&args[0], &mut unch_buf);
                    for &u in &unch_buf {
                        env.mark_var_bound(u);
                    }
                }
                _ => {}
            }
        }
    }
    if is_form {
        totality.check_form_total(rhs, has_primed, false, &env)
    } else {
        totality.check_expr_total_shape_with_prime(rhs, has_primed, &env).is_some()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const SPEC: &str = r#"---- MODULE Erase ----
EXTENDS Integers
VARIABLE x, a, b
Init == x = 0 /\ a = 1 /\ b = 2
Next == x' = 1 - x /\ a' = b /\ b' = a
Inv == x \in {0, 1}
===="#;

    fn candidate(source: &str) -> Option<FieldProjection> {
        let dir = tlx_testkit::TempDir::with_spec("erasure-proof", source, "");
        let mut program = Program::load(&dir.join("Erase.tla"), &[]).unwrap();
        program.resolve_all_root();
        let expr = |name: &str| {
            let def = program.defs.iter().find(|d| &*d.name == name).unwrap();
            let DefKind::Op(e) = &def.kind else { panic!() };
            e.clone()
        };
        unobserved_projection(&program, &expr("Init"), &expr("Next"), &[expr("Inv")])
    }

    #[test]
    fn certificate_contains_actual_literals_and_simultaneous_copy_cycle() {
        let projection = candidate(SPEC).unwrap();
        assert_eq!(projection.fields, ["a", "b"]);
        let proof = projection.certificate.unwrap();
        assert!(proof.contains("sem.number (1)"));
        assert!(proof.contains("sem.number (2)"));
        assert!(proof.contains("| 0 => h ⟨1, by decide⟩"));
        assert!(proof.contains("| 1 => h ⟨0, by decide⟩"));
        assert!(proof.contains("GeneratedErasure"));
        assert!(proof.contains("theorem certificate : Certificate"));
        assert!(proof.contains("theorem reduced_automorphism_of_concrete"));
    }

    #[test]
    fn structured_total_expressions_are_erased_and_partial_or_overflowing_refuse() {
        let structured = r#"---- MODULE Erase ----
EXTENDS Naturals, Sequences
VARIABLE x, log, stats, audit
Init == x = 0 /\ log = <<>> /\ stats = [k \in {0, 1} |-> FALSE] /\ audit = {}
Next == /\ x' = 1 - x
        /\ log' = IF Len(log) < 2 THEN Append(log, [kind |-> "flip", v |-> x]) ELSE <<>>
        /\ stats' = [stats EXCEPT ![x] = TRUE]
        /\ audit' = audit \cup {[who |-> x, ok |-> stats[x]]}
Inv == x \in {0, 1}
===="#;
        let proj = candidate(structured).expect("total structured ghost updates must certify");
        assert_eq!(proj.fields, ["log", "stats", "audit"]);
        let proof = proj.certificate.unwrap();
        assert!(proof.contains("sem.initExpr"));
        assert!(proof.contains("sem.updateExpr"));

        for bad in [
            "---- MODULE Erase ----\nEXTENDS Integers\nVARIABLE x, bad\nInit == x = 0 /\\ bad = 0\nNext == x' = 1 - x /\\ bad' = 1 \\div 0\nInv == x \\in {0, 1}\n====",
            "---- MODULE Erase ----\nEXTENDS Naturals, Sequences\nVARIABLE x, bad\nInit == x = 0 /\\ bad = <<>>\nNext == x' = 1 - x /\\ bad' = bad[1]\nInv == x \\in {0, 1}\n====",
            "---- MODULE Erase ----\nEXTENDS Naturals\nVARIABLE x, bad\nInit == x = 0 /\\ bad = 0\nNext == x' = 1 - x /\\ bad' = bad + 1\nInv == x \\in {0, 1}\n====",
            "---- MODULE Erase ----\nEXTENDS Naturals\nVARIABLE x, bad\nInit == x = 0 /\\ bad = 0\nNext == x' = 1 - x /\\ bad' = x'\nInv == x \\in {0, 1}\n====",
        ] {
            assert!(candidate(bad).is_none(), "must refuse: {bad}");
        }
    }

    #[test]
    fn iterative_pruning_erases_certifiable_dead_vars_and_retains_uncertifiable_cone() {
        let spec = r#"---- MODULE Erase ----
EXTENDS Naturals
VARIABLE x, bad, dep, good
Init == x = 0 /\ bad = 0 /\ dep = 1 /\ good = {}
Next == x' = 1 - x /\ bad' = bad + dep /\ dep' = 1 /\ good' = good \cup {[v |-> x]}
Inv == x \in {0, 1}
===="#;
        let proj = candidate(spec).expect("good should survive pruning of bad/dep");
        assert_eq!(proj.fields, ["good"]);
    }

    #[test]
    fn incomplete_updates_and_observed_cycles_cannot_be_erased() {
        for spec in [
            SPEC.replace("Next ==", "Next == UNCHANGED x \\/ (").replace("\nInv ==", ")\nInv =="),
            SPEC.replace("Inv ==", "Inv == a = b /\\"),
            SPEC.replace("b' = a", "b' = a /\\ UNCHANGED b"),
        ] {
            assert!(candidate(&spec).is_none(), "{spec}");
        }
    }

    #[test]
    fn shape_inference_tracks_implies_forall_and_action_subscript_writes() {
        for write_x in ["(x >= 1 => x' = 2)", "(\\A i \\in {1} : x' = 2)", "([x' = 2]_x)", "(<<x' = 2>>_x)"] {
            let spec = format!(
                "---- MODULE Erase ----\nEXTENDS Naturals\nVARIABLES x, h\n\
                 Init == x = 1 /\\ h = 1\n\
                 Next == \\/ ({write_x} /\\ h' = x)\n\
                         \\/ (UNCHANGED x /\\ h' = <<1>>[h])\n\
                 Inv == x \\in {{1, 2}}\n===="
            );
            assert!(candidate(&spec).is_none(), "must refuse out-of-bounds lookup via {write_x}");
        }
    }

    #[test]
    fn fixed_schema_record_field_erasure_across_merges_and_negative_controls() {
        // Positive: @@/:>, EXCEPT, Record, IF, CASE, DOMAIN rec, and opaque RECURSIVE helper.
        let spec = r#"---- MODULE Erase ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x, meta
RECURSIVE SumSeq(_)
SumSeq(s) == IF Len(s) = 0 THEN 0 ELSE s[1] + SumSeq(Tail(s))
Init == x = 0 /\ meta = [cnt |-> 0, tag |-> <<"init">>, aux |-> 0]
StepAtAt ==
    /\ x = 0 /\ x' = 1
    /\ "cnt" \in DOMAIN meta
    /\ SumSeq(<<x, 1>>) >= 0
    /\ meta' = ("cnt" :> (IF meta.cnt < 2 THEN meta.cnt + 1 ELSE 0)) @@ ("tag" :> <<"step", x>>) @@ meta
StepExcept ==
    /\ x = 1 /\ x' = 0
    /\ meta' = [meta EXCEPT !.tag = <<"back", x>>, !.aux = x']
StepCase ==
    /\ x' = x
    /\ meta' = CASE x = 0 -> [cnt |-> meta.cnt, tag |-> <<"c0">>, aux |-> 0]
               []   OTHER -> IF meta.cnt = 0
                             THEN [cnt |-> 0, tag |-> <<"c1">>, aux |-> 1]
                             ELSE meta
Next == StepAtAt \/ StepExcept \/ StepCase
Inv == x \in {0, 1} /\ meta.cnt \in 0..2
===="#;
        let proj = candidate(spec).expect("dead fields tag and aux should erase");
        assert_eq!(proj.fields, ["meta.aux", "meta.tag"]);
        let proof = proj.certificate.unwrap();
        assert!(proof.contains("meta.tag"));
        assert!(proof.contains("meta.aux"));
        assert!(proof.contains("theorem reduced_automorphism_of_concrete"));

        // Negative 1: @@ merges an out-of-schema key (changes DOMAIN meta).
        let extra_key = r#"---- MODULE Erase ----
EXTENDS Naturals, TLC
VARIABLE x, meta
Init == x = 0 /\ meta = [live |-> 0, dead |-> 0]
Next == x' = 1 - x /\ meta' = ("extra" :> 1) @@ ("dead" :> x) @@ meta
Inv == x \in {0, 1} /\ ("extra" \in DOMAIN meta \/ meta.live = 0)
===="#;
        assert!(candidate(extra_key).is_none(), "out-of-schema @@ key must refuse");

        // Negative 2: dead field RHS can error (division by zero).
        let err_rhs = r#"---- MODULE Erase ----
EXTENDS Integers, TLC
VARIABLE x, meta
Init == x = 0 /\ meta = [live |-> 0, dead |-> 0]
Next == x' = 1 - x /\ meta' = ("dead" :> (1 \div 0)) @@ meta
Inv == x \in {0, 1} /\ meta.live = 0
===="#;
        assert!(candidate(err_rhs).is_none(), "partial dead field RHS must refuse");

        // Negative 3: opaque RECURSIVE helper transitively reads meta.dead.
        let rec_reads = r#"---- MODULE Erase ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x, meta
RECURSIVE Peek(_)
Peek(n) == IF n = 0 THEN meta.dead ELSE Peek(n - 1)
Init == x = 0 /\ meta = [live |-> 0, dead |-> 0]
Next == x' = 1 - x /\ Peek(1) >= 0 /\ meta' = ("dead" :> x) @@ meta
Inv == x \in {0, 1} /\ meta.live = 0
===="#;
        assert!(candidate(rec_reads).is_none(), "opaque RECURSIVE reading meta must force all fields live");

        // Negative 4: bare record equality or dynamic index forces all fields live.
        for bad_read in ["meta = [live |-> 0, dead |-> 0]", "meta[IF x = 0 THEN \"live\" ELSE \"dead\"] = 0"] {
            let bare = format!(
                "---- MODULE Erase ----\nEXTENDS Naturals, TLC\nVARIABLE x, meta\n\
                 Init == x = 0 /\\ meta = [live |-> 0, dead |-> 0]\n\
                 Next == x' = 1 - x /\\ meta' = (\"dead\" :> x) @@ meta\n\
                 Inv == x \\in {{0, 1}} /\\ {bad_read}\n===="
            );
            assert!(candidate(&bare).is_none(), "must refuse bare/dynamic read: {bad_read}");
        }
    }
}

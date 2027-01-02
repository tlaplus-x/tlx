//! Lean `GeneratedErasure` certificate emitter for whole-variable and
//! inductive nested fixed-schema record-leaf erasure (`ErasureRule.RecordModel`).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;
use std::sync::Arc;

use crate::{builtins::Builtin as B, hir::*, optimize::lean::literal, Program};

use super::super::{Branch, CheckSpec, OpenCert};
use super::record_fields::{
    expr_reads_independent_of_hidden, extract_var_field_path, format_field_path, is_var_field_path_read, prepare_erased_branch_hir,
    rewrite_record_domains, ErasedBranchHirPolicy, HiddenSlot, PartialRecordPlan, RecordBranchBinding, RecordSchema, RetentionTree,
};
use super::{branch_hidden_binding_with_prime, resolve_branch_scratch, HiddenBinding};

pub(in crate::optimize::phase) enum ProjectedSlot {
    Frame,
    Assign(Expr),
}

pub(in crate::optimize::phase) struct ProjectedBranch {
    pub(in crate::optimize::phase) eff_branch: Branch,
    pub(in crate::optimize::phase) rewritten_branch: Branch,
    pub(in crate::optimize::phase) guard_id: usize,
    pub(in crate::optimize::phase) slot_bindings: Vec<ProjectedSlot>,
    pub(in crate::optimize::phase) shadowed: Vec<Expr>,
}

/// One validated shadowed/conditional expression obligation lowered for a branch.
#[derive(Clone, Copy, Debug)]
pub(in crate::optimize::phase) struct ShadowedOblSpec {
    pub(in crate::optimize::phase) branch: usize,
    pub(in crate::optimize::phase) guard_id: usize,
    pub(in crate::optimize::phase) term_id: usize,
}

pub(in crate::optimize::phase) struct RecordBranchData {
    pub(in crate::optimize::phase) guard_id: usize,
    pub(in crate::optimize::phase) update: String,
    pub(in crate::optimize::phase) shadowed: Vec<ShadowedOblSpec>,
}

pub(in crate::optimize::phase) struct PreparedRecordErasure<'a> {
    pub(in crate::optimize::phase) partial_vars: Vec<(VarId, &'a PartialRecordPlan)>,
    pub(in crate::optimize::phase) partial_idx: BTreeMap<VarId, usize>,
    pub(in crate::optimize::phase) live_leaves: Vec<(usize, Vec<Arc<str>>)>,
    pub(in crate::optimize::phase) whole_hidden: usize,
    pub(in crate::optimize::phase) slots: Vec<HiddenSlot>,
    pub(in crate::optimize::phase) atoms: Vec<String>,
    pub(in crate::optimize::phase) init_data: Vec<RecordBranchData>,
    pub(in crate::optimize::phase) step_data: Vec<RecordBranchData>,
    pub(in crate::optimize::phase) observations: Vec<String>,
    pub(in crate::optimize::phase) init_obs: Vec<String>,
    pub(in crate::optimize::phase) constraints: Vec<String>,
    pub(in crate::optimize::phase) action_constraints: Vec<String>,
    pub(in crate::optimize::phase) action_obs: Vec<String>,
}

pub(in crate::optimize::phase) struct Emitter<'a> {
    pub(in crate::optimize::phase) program: &'a Program,
    pub(in crate::optimize::phase) omitted_whole: &'a [VarId],
    pub(in crate::optimize::phase) partial: &'a BTreeMap<VarId, PartialRecordPlan>,
    /// Full coarsened schema environment across all fixed-schema variables
    /// (including fully live copy sources such as `r2' = r1`).
    pub(in crate::optimize::phase) all_schemas: BTreeMap<VarId, RecordSchema>,
    /// Schemas restricted to erased/partial variables (for `DOMAIN` rewriting
    /// and hidden-read independence checks).
    pub(in crate::optimize::phase) schemas: BTreeMap<VarId, RecordSchema>,
    pub(in crate::optimize::phase) slots: Vec<HiddenSlot>,
    pub(in crate::optimize::phase) opaque_vars: &'a HashMap<DefId, Option<BTreeSet<VarId>>>,
    pub(in crate::optimize::phase) atoms: Vec<String>,
}

impl<'a> Emitter<'a> {
    pub(in crate::optimize::phase) fn new(
        program: &'a Program,
        omitted_whole: &'a [VarId],
        partial: &'a BTreeMap<VarId, PartialRecordPlan>,
        all_schemas: &BTreeMap<VarId, RecordSchema>,
        opaque_vars: &'a HashMap<DefId, Option<BTreeSet<VarId>>>,
    ) -> Self {
        let mut slots = Vec::new();
        let mut schemas = BTreeMap::new();
        for &v in omitted_whole {
            slots.push(HiddenSlot::WholeVar(v));
            if let Some(schema) = all_schemas.get(&v) {
                schemas.insert(v, schema.clone());
            }
        }
        for (&v, plan) in partial {
            schemas.insert(v, plan.schema());
            for path in plan.dead_leaves() {
                slots.push(HiddenSlot::RecordLeaf(v, path));
            }
        }
        let mut full_schemas = all_schemas.clone();
        for (&v, plan) in partial {
            full_schemas.insert(v, plan.schema());
        }
        Self { program, omitted_whole, partial, all_schemas: full_schemas, schemas, slots, opaque_vars, atoms: Vec::new() }
    }

    pub(super) fn slot_name(&self, slot: &HiddenSlot) -> String {
        match slot {
            HiddenSlot::WholeVar(v) => self.program.vars[v.idx()].name.to_string(),
            HiddenSlot::RecordLeaf(v, path) => format_field_path(&self.program.vars[v.idx()].name, path),
        }
    }

    pub(super) fn independent(&self, e: &Expr) -> bool {
        expr_reads_independent_of_hidden(e, self.omitted_whole, self.partial, &self.schemas, self.opaque_vars, true)
    }

    pub(in crate::optimize::phase) fn atom(&mut self, e: &Expr) -> Option<usize> {
        if !self.independent(e) {
            return None;
        }
        let rewritten = rewrite_record_domains(e, &self.schemas);
        let id = self.atoms.len();
        self.atoms.push(format!("{rewritten:#?}"));
        Some(id)
    }

    pub(super) fn hidden_atom(&mut self, desc: String) -> usize {
        let id = self.atoms.len();
        self.atoms.push(desc);
        id
    }

    pub(super) fn frame(&self, e: &Expr) -> Option<Expr> {
        match &*e.kind {
            ExprKind::Var(v) if self.omitted_whole.contains(v) => Some(Expr::new(ExprKind::Tuple(vec![]), e.span)),
            ExprKind::Var(_) => Some(e.clone()),
            ExprKind::Tuple(es) => Some(Expr::new(ExprKind::Tuple(es.iter().map(|x| self.frame(x)).collect::<Option<_>>()?), e.span)),
            _ => self.independent(e).then(|| e.clone()),
        }
    }

    fn transfer_rhs(&mut self, slot: &HiddenSlot, rhs: &Expr, primed: bool) -> Option<String> {
        let label = self.slot_name(slot);
        Some(match &*rhs.kind {
            ExprKind::Num(n) if i32::try_from(*n).is_ok() => format!("sem.number ({n})"),
            ExprKind::Str(s) => format!("sem.string {}", literal(s)),
            ExprKind::Bool(b) => format!("sem.boolean {b}"),
            ExprKind::Var(u) if primed => {
                if let Some(i) = self.slots.iter().position(|s| *s == HiddenSlot::WholeVar(*u)) {
                    format!("h ⟨{i}, by decide⟩")
                } else if self.independent(rhs) {
                    format!("sem.value {} c", self.atom(rhs)?)
                } else {
                    let id = self.hidden_atom(format!("Hidden update expr for {label} HIR: {rhs:#?}"));
                    format!("sem.updateExpr {id} c d choice.2 h")
                }
            }
            _ if primed && extract_var_field_path(rhs).is_some() => {
                let (u, p) = extract_var_field_path(rhs).unwrap();
                if let Some(i) = self.slots.iter().position(|s| *s == HiddenSlot::RecordLeaf(u, p.clone())) {
                    format!("h ⟨{i}, by decide⟩")
                } else if self.independent(rhs) {
                    format!("sem.value {} c", self.atom(rhs)?)
                } else {
                    let id = self.hidden_atom(format!("Hidden update expr for {label} HIR: {rhs:#?}"));
                    format!("sem.updateExpr {id} c d choice.2 h")
                }
            }
            _ if !primed => {
                let id = self.hidden_atom(format!("Hidden init expr for {label} HIR: {rhs:#?}"));
                format!("sem.initExpr {id} c choice.2")
            }
            _ => {
                let id = self.hidden_atom(format!("Hidden update expr for {label} HIR: {rhs:#?}"));
                format!("sem.updateExpr {id} c d choice.2 h")
            }
        })
    }

    fn record_transfer_rhs(
        &mut self,
        slot: &HiddenSlot,
        rhs: &Expr,
        primed: bool,
        live_lookup: &BTreeMap<(VarId, Vec<Arc<str>>), usize>,
    ) -> Option<String> {
        let label = self.slot_name(slot);
        Some(match &*rhs.kind {
            ExprKind::Num(n) if i32::try_from(*n).is_ok() => format!("sem.number ({n})"),
            ExprKind::Str(s) => format!("sem.string {}", literal(s)),
            ExprKind::Bool(b) => format!("sem.boolean {b}"),
            ExprKind::Var(u) if primed => {
                if let Some(i) = self.slots.iter().position(|s| *s == HiddenSlot::WholeVar(*u)) {
                    format!("h ⟨{i}, by decide⟩")
                } else if self.independent(rhs) {
                    format!("sem.value {} c lvc", self.atom(rhs)?)
                } else {
                    let id = self.hidden_atom(format!("Hidden update expr for {label} HIR: {rhs:#?}"));
                    format!("sem.updateExpr {id} c d lvc lvd choice.2 h")
                }
            }
            _ if primed && extract_var_field_path(rhs).is_some() => {
                let (u, p) = extract_var_field_path(rhs).unwrap();
                if let Some(i) = self.slots.iter().position(|s| *s == HiddenSlot::RecordLeaf(u, p.clone())) {
                    format!("h ⟨{i}, by decide⟩")
                } else if let Some(&li) = live_lookup.get(&(u, p)) {
                    format!("(lvc ⟨{li}, by decide⟩).getD sem.defaultVal")
                } else if self.independent(rhs) {
                    format!("sem.value {} c lvc", self.atom(rhs)?)
                } else {
                    let id = self.hidden_atom(format!("Hidden update expr for {label} HIR: {rhs:#?}"));
                    format!("sem.updateExpr {id} c d lvc lvd choice.2 h")
                }
            }
            _ if !primed => {
                let id = self.hidden_atom(format!("Hidden init expr for {label} HIR: {rhs:#?}"));
                format!("sem.initExpr {id} c lvc choice.2")
            }
            _ => {
                let id = self.hidden_atom(format!("Hidden update expr for {label} HIR: {rhs:#?}"));
                format!("sem.updateExpr {id} c d lvc lvd choice.2 h")
            }
        })
    }

    /// Resolve scratch assignments, delegate shared HIR record-binding and
    /// obligation collection to [`prepare_erased_branch_hir`], classify hidden
    /// slots, and intern the reduced branch guard.
    pub(in crate::optimize::phase) fn prepare_branch(&mut self, b: &Branch, primed: bool) -> Option<ProjectedBranch> {
        let (eff_terms, resolved_rhs) =
            if primed { resolve_branch_scratch(b, self.omitted_whole)? } else { (b.terms.clone(), BTreeMap::new()) };
        let eff_branch = Branch { bounds: b.bounds.clone(), terms: eff_terms };
        let policy = ErasedBranchHirPolicy {
            omitted_whole: self.omitted_whole,
            partial: self.partial,
            all_schemas: &self.all_schemas,
            schemas: &self.schemas,
            opaque_vars: self.opaque_vars,
            primed,
            allow_output: true,
            reject_omitted_in_retained: true,
            keep_omitted_eq: false,
            validate_partial_shadowed_indep: false,
        };
        let hir = prepare_erased_branch_hir(&eff_branch, Some(b), &policy, |term| {
            let ExprKind::Builtin { op: B::Unchanged, args } = &*term.kind else { return None };
            Some(Expr::new(ExprKind::Builtin { op: B::Unchanged, args: vec![self.frame(&args[0])?] }, term.span))
        })?;

        let mut slot_bindings = Vec::with_capacity(self.slots.len());
        for slot in &self.slots {
            let binding = match slot {
                HiddenSlot::WholeVar(v) => {
                    if let Some(rhs) = resolved_rhs.get(v) {
                        ProjectedSlot::Assign(rhs.clone())
                    } else if let Some(bind) = hir.whole_record_bindings.get(v) {
                        match bind {
                            RecordBranchBinding::Unchanged => ProjectedSlot::Frame,
                            RecordBranchBinding::Assign { term_idx, .. } => {
                                let ExprKind::Builtin { op: B::Eq, args } = &*eff_branch.terms[*term_idx].kind else {
                                    return None;
                                };
                                ProjectedSlot::Assign(args[1].clone())
                            }
                        }
                    } else {
                        match branch_hidden_binding_with_prime(&eff_branch, *v, primed, primed)? {
                            HiddenBinding::Unchanged => ProjectedSlot::Frame,
                            HiddenBinding::Assign { rhs, .. } => ProjectedSlot::Assign(rhs),
                        }
                    }
                }
                HiddenSlot::RecordLeaf(v, path) => match &hir.partial_bindings[v] {
                    RecordBranchBinding::Unchanged => ProjectedSlot::Frame,
                    RecordBranchBinding::Assign { decomposed, .. } => {
                        let rhs = decomposed.get_leaf(path)?;
                        if primed && is_var_field_path_read(rhs, Some(*v), path) {
                            ProjectedSlot::Frame
                        } else {
                            ProjectedSlot::Assign(rhs.clone())
                        }
                    }
                },
            };
            slot_bindings.push(binding);
        }

        let guard_id = self.hidden_atom(format!("bounds: {:#?}\nterms: {:#?}", hir.rewritten_branch.bounds, hir.rewritten_branch.terms));
        Some(ProjectedBranch { eff_branch, rewritten_branch: hir.rewritten_branch, guard_id, slot_bindings, shadowed: hir.shadowed })
    }

    /// Lower one branch for flat `ErasureRule.Model` / `ErasedTemporalRule` callers.
    pub(in crate::optimize::phase) fn branch(&mut self, b: &Branch, primed: bool) -> Option<(String, String)> {
        let proj = self.prepare_branch(b, primed)?;
        let slots = self.slots.clone();
        let mut values = Vec::with_capacity(slots.len());
        for (slot_idx, (slot, binding)) in slots.iter().zip(proj.slot_bindings).enumerate() {
            let val = match binding {
                ProjectedSlot::Frame => format!("h ⟨{slot_idx}, by decide⟩"),
                ProjectedSlot::Assign(rhs) => self.transfer_rhs(slot, &rhs, primed)?,
            };
            values.push(val);
        }
        let d = if primed { "d" } else { "c" };
        let update = render_slot_update_fn(&values);
        Some((format!("sem.test {} c {d} choice.2", proj.guard_id), update))
    }

    /// Lower one branch for `ErasureRule.RecordModel`, recording validated
    /// `(branch, guard_id, term_id)` shadowed-term obligations alongside live-sibling reads.
    fn record_branch(
        &mut self,
        branch_idx: usize,
        b: &Branch,
        primed: bool,
        live_lookup: &BTreeMap<(VarId, Vec<Arc<str>>), usize>,
    ) -> Option<RecordBranchData> {
        let proj = self.prepare_branch(b, primed)?;
        let slots = self.slots.clone();
        let mut values = Vec::with_capacity(slots.len());
        for (slot_idx, (slot, binding)) in slots.iter().zip(proj.slot_bindings).enumerate() {
            let val = match binding {
                ProjectedSlot::Frame => format!("h ⟨{slot_idx}, by decide⟩"),
                ProjectedSlot::Assign(rhs) => self.record_transfer_rhs(slot, &rhs, primed, live_lookup)?,
            };
            values.push(val);
        }
        let mut shadowed = Vec::with_capacity(proj.shadowed.len());
        let kind = if primed { "step" } else { "init" };
        for sh in &proj.shadowed {
            let term_id = self.hidden_atom(format!("Shadowed {kind} expr (guard {}) HIR: {sh:#?}", proj.guard_id));
            shadowed.push(ShadowedOblSpec { branch: branch_idx, guard_id: proj.guard_id, term_id });
        }
        Some(RecordBranchData { guard_id: proj.guard_id, update: render_slot_update_fn(&values), shadowed })
    }

    /// Lower `(initial, steps, spec)` into reusable `ErasureRule.RecordModel`
    /// data shared by standalone `GeneratedErasure` and composed
    /// `DerivedState -> Erasure` certificates.
    pub(in crate::optimize::phase) fn prepare_record_erasure(
        &mut self,
        initial: &[Branch],
        steps: &[Branch],
        spec: CheckSpec<'_>,
    ) -> Option<PreparedRecordErasure<'a>> {
        if self.slots.is_empty() || initial.is_empty() || steps.is_empty() {
            return None;
        }
        let partial_vars: Vec<(VarId, &'a PartialRecordPlan)> = self.partial.iter().map(|(&v, p)| (v, p)).collect();
        let partial_idx: BTreeMap<VarId, usize> = partial_vars.iter().enumerate().map(|(i, &(v, _))| (v, i)).collect();
        let mut live_leaves: Vec<(usize, Vec<Arc<str>>)> = Vec::new();
        let mut live_lookup: BTreeMap<(VarId, Vec<Arc<str>>), usize> = BTreeMap::new();
        for (ri, &(v, plan)) in partial_vars.iter().enumerate() {
            for path in plan.live_leaves() {
                let li = live_leaves.len();
                live_lookup.insert((v, path.clone()), li);
                live_leaves.push((ri, path));
            }
        }

        let init_data =
            initial.iter().enumerate().map(|(bi, b)| self.record_branch(bi, b, false, &live_lookup)).collect::<Option<Vec<_>>>()?;
        let step_data =
            steps.iter().enumerate().map(|(bi, b)| self.record_branch(bi, b, true, &live_lookup)).collect::<Option<Vec<_>>>()?;
        let observations =
            spec.invariants.iter().map(|e| Some(format!("sem.observe {} c lvc", self.atom(e)?))).collect::<Option<Vec<_>>>()?;
        let init_obs = spec.init_props.iter().map(|e| Some(format!("sem.observe {} c lvc", self.atom(e)?))).collect::<Option<Vec<_>>>()?;
        let constraints =
            spec.constraints.iter().map(|e| Some(format!("sem.observe {} c lvc", self.atom(e)?))).collect::<Option<Vec<_>>>()?;
        let action_constraints = spec
            .action_constraints
            .iter()
            .map(|e| Some(format!("sem.actionObserve {} c d lvc lvd", self.atom(e)?)))
            .collect::<Option<Vec<_>>>()?;
        let action_obs = spec
            .action_props
            .iter()
            .map(|e| Some(format!("sem.actionObserve {} c d lvc lvd", self.atom(e)?)))
            .collect::<Option<Vec<_>>>()?;
        Some(PreparedRecordErasure {
            partial_vars,
            partial_idx,
            live_leaves,
            whole_hidden: self.omitted_whole.len(),
            slots: self.slots.clone(),
            atoms: self.atoms.clone(),
            init_data,
            step_data,
            observations,
            init_obs,
            constraints,
            action_constraints,
            action_obs,
        })
    }

    pub(in crate::optimize::phase) fn emit(&mut self, initial: &[Branch], steps: &[Branch], spec: CheckSpec<'_>) -> Option<OpenCert> {
        let prep = self.prepare_record_erasure(initial, steps, spec)?;
        let constrained = spec.is_constrained();

        let mut out = String::from(include_str!("../../ErasureCertificate.lean"));
        out.push_str(
            "\nnamespace TlxOptimization.GeneratedErasure\n\
             open TlxOptimization ErasureRule\n\
             noncomputable section\n\
             set_option linter.unusedVariables false\n",
        );
        write_record_schema_tables(&mut out, &prep.partial_vars, &prep.partial_idx, &prep.live_leaves, prep.whole_hidden, &prep.slots);
        write_record_semantics_and_atoms(&mut out, &prep.atoms, constrained);
        write_record_branch_and_model(
            &mut out,
            &prep,
            &RecordModelEmitConfig {
                params: RECORD_PARAMS,
                init_count_ty: "InitCount",
                step_count_ty: "StepCount",
                emit_branch_counts: true,
                choice_ty: "Choice",
                init_fn: "initial",
                seed_fn: "seed",
                step_fn: "step",
                update_fn: "update",
                observe_fn: "observe",
                init_observe_fn: "initObserve",
                constraint_fn: "constraint",
                action_constraint_fn: "actionConstraint",
                action_observe_fn: "actionObserve",
                model_name: "model",
                step_frame_clause: "",
                constrained,
            },
        );

        Some(
            OpenCert::standard(out, "GeneratedErasure", "(model sem).ValidState", constrained)
                .with_extra(RECORD_MODEL_EXTRA_DECLS, RECORD_MODEL_EXTRA_AXIOMS),
        )
    }
}

fn render_slot_update_fn(values: &[String]) -> String {
    let mut update = "fun i => match i.val with\n".to_owned();
    for (i, value) in values.iter().enumerate() {
        writeln!(update, "    | {i} => {value}").unwrap();
    }
    // Unreachable for `Fin HiddenCount`; avoids a dependent match without
    // introducing an inhabitant or correctness premise.
    writeln!(update, "    | _ => {}", values[0]).unwrap();
    update
}

fn render_field_path(path: &[Arc<str>]) -> String {
    let items: Vec<String> = path.iter().map(|seg| literal(seg)).collect();
    format!("[{}]", items.join(", "))
}

fn render_retention_tree(tree: &RetentionTree) -> String {
    match tree {
        RetentionTree::Leaf { live } => format!("RecordSchema.leaf {live}"),
        RetentionTree::Record(children) => {
            let items: Vec<String> = children.iter().map(|(k, c)| format!("({}, {})", literal(k), render_retention_tree(c))).collect();
            format!("RecordSchema.record [{}]", items.join(", "))
        }
    }
}

pub(in crate::optimize::phase) fn write_record_schema_tables(
    out: &mut String,
    partial_vars: &[(VarId, &PartialRecordPlan)],
    partial_idx: &BTreeMap<VarId, usize>,
    live_leaves: &[(usize, Vec<Arc<str>>)],
    whole_hidden: usize,
    slots: &[HiddenSlot],
) {
    let partial_count = partial_vars.len();
    let live_count = live_leaves.len();
    let hidden_count = slots.len();
    writeln!(out, "abbrev PartialCount : Nat := {partial_count}").unwrap();
    writeln!(out, "abbrev WholeHidden : Nat := {whole_hidden}").unwrap();
    writeln!(out, "abbrev LiveLeafCount : Nat := {live_count}").unwrap();
    writeln!(out, "abbrev HiddenCount : Nat := {hidden_count}").unwrap();

    if partial_count == 0 {
        out.push_str("def partialSchema (r : Fin PartialCount) : RecordSchema := Fin.elim0 r\n");
    } else {
        out.push_str("def partialSchema (r : Fin PartialCount) : RecordSchema :=\n  match r.val with\n");
        for (ri, (_, plan)) in partial_vars.iter().enumerate() {
            writeln!(out, "  | {ri} => {}", render_retention_tree(&plan.tree)).unwrap();
        }
        out.push_str("  | _ => RecordSchema.leaf true\n");
    }

    if live_count == 0 {
        out.push_str(
            "def liveOrigin (i : Fin LiveLeafCount) : Fin PartialCount × FieldPath := Fin.elim0 i\n\
             def liveSlot (_ : Fin PartialCount) (_ : FieldPath) : Option (Fin LiveLeafCount) := none\n",
        );
    } else {
        out.push_str("def liveOrigin (i : Fin LiveLeafCount) : Fin PartialCount × FieldPath :=\n  match i.val with\n");
        for (li, (ri, path)) in live_leaves.iter().enumerate() {
            writeln!(out, "  | {li} => (⟨{ri}, by decide⟩, {})", render_field_path(path)).unwrap();
        }
        out.push_str("  | _ => (⟨0, by decide⟩, [])\n");

        out.push_str("def liveSlot (r : Fin PartialCount) (p : FieldPath) : Option (Fin LiveLeafCount) :=\n  match r.val, p with\n");
        for (li, (ri, path)) in live_leaves.iter().enumerate() {
            writeln!(out, "  | {ri}, {} => some ⟨{li}, by decide⟩", render_field_path(path)).unwrap();
        }
        out.push_str("  | _, _ => none\n");
    }

    let first_origin = match &slots[0] {
        HiddenSlot::WholeVar(_) => "Sum.inl ⟨0, by decide⟩".to_string(),
        HiddenSlot::RecordLeaf(v, path) => format!("Sum.inr (⟨{}, by decide⟩, {})", partial_idx[v], render_field_path(path)),
    };
    out.push_str("def slotOrigin (i : Fin HiddenCount) : Sum (Fin WholeHidden) (Fin PartialCount × FieldPath) :=\n  match i.val with\n");
    let mut whole_idx = 0usize;
    for (si, slot) in slots.iter().enumerate() {
        match slot {
            HiddenSlot::WholeVar(_) => {
                writeln!(out, "  | {si} => Sum.inl ⟨{whole_idx}, by decide⟩").unwrap();
                whole_idx += 1;
            }
            HiddenSlot::RecordLeaf(v, path) => {
                writeln!(out, "  | {si} => Sum.inr (⟨{}, by decide⟩, {})", partial_idx[v], render_field_path(path)).unwrap();
            }
        }
    }
    writeln!(out, "  | _ => {first_origin}").unwrap();

    if whole_hidden == 0 {
        out.push_str("def wholeSlot (w : Fin WholeHidden) : Fin HiddenCount := Fin.elim0 w\n");
    } else {
        out.push_str("def wholeSlot (w : Fin WholeHidden) : Fin HiddenCount :=\n  match w.val with\n");
        for wi in 0..whole_hidden {
            writeln!(out, "  | {wi} => ⟨{wi}, by decide⟩").unwrap();
        }
        out.push_str("  | _ => ⟨0, by decide⟩\n");
    }

    if partial_count == 0 {
        out.push_str("def deadSlot (_ : Fin PartialCount) (_ : FieldPath) : Option (Fin HiddenCount) := none\n");
    } else {
        out.push_str("def deadSlot (r : Fin PartialCount) (p : FieldPath) : Option (Fin HiddenCount) :=\n  match r.val, p with\n");
        for (si, slot) in slots.iter().enumerate() {
            if let HiddenSlot::RecordLeaf(v, path) = slot {
                writeln!(out, "  | {}, {} => some ⟨{si}, by decide⟩", partial_idx[v], render_field_path(path)).unwrap();
            }
        }
        out.push_str("  | _, _ => none\n");
    }

    out.push_str(
        "theorem schema_well_formed : ∀ r : Fin PartialCount,\n\
         \x20 (partialSchema r).wellFormed = true ∧ (partialSchema r).hasLive = true ∧ (partialSchema r).hasDead = true := by decide\n\
         theorem live_origin_valid : ∀ i : Fin LiveLeafCount,\n\
         \x20 (partialSchema (liveOrigin i).1).isLiveLeaf (liveOrigin i).2 = true ∧\n\
         \x20 liveSlot (liveOrigin i).1 (liveOrigin i).2 = some i := by decide\n\
         theorem live_slot_complete : ∀ r : Fin PartialCount,\n\
         \x20 allLiveMapped r liveSlot liveOrigin [] (partialSchema r) = true := by decide\n\
         theorem slot_origin_valid : ∀ i : Fin HiddenCount,\n\
         \x20 slotOriginOk partialSchema slotOrigin wholeSlot deadSlot i = true := by decide\n\
         theorem whole_slot_valid : ∀ w : Fin WholeHidden, slotOrigin (wholeSlot w) = .inl w := by decide\n\
         theorem dead_slot_complete : ∀ r : Fin PartialCount,\n\
         \x20 allDeadMapped r deadSlot slotOrigin [] (partialSchema r) = true := by decide\n",
    );
}

fn format_shadowed_obl_list(obls: &[ShadowedOblSpec]) -> String {
    let items: Vec<String> = obls.iter().map(|o| format!("⟨{}, {}, {}⟩", o.branch, o.guard_id, o.term_id)).collect();
    format!("[{}]", items.join(", "))
}

/// Emit validated guarded shadowed-term obligation tables and kernel-decided
/// branch completeness/guard-matching proofs (`init_shadowed_ok`,
/// `step_shadowed_ok`), shared across standalone `GeneratedErasure`, sequential
/// `DerivedState -> Erasure`, and composed `GeneratedErasedEquivSymmetry`.
pub(in crate::optimize::phase) fn write_shadowed_obligation_tables(
    out: &mut String,
    init_count_ty: &str,
    step_count_ty: &str,
    init_guard_expr: &str,
    step_guard_expr: &str,
    init_obls: &[&[ShadowedOblSpec]],
    step_obls: &[&[ShadowedOblSpec]],
) {
    let all_init: Vec<ShadowedOblSpec> = init_obls.iter().flat_map(|xs| xs.iter().copied()).collect();
    let all_step: Vec<ShadowedOblSpec> = step_obls.iter().flat_map(|xs| xs.iter().copied()).collect();
    writeln!(out, "def validatedInitShadowed : List ShadowedObl := {}", format_shadowed_obl_list(&all_init)).unwrap();
    writeln!(out, "def validatedStepShadowed : List ShadowedObl := {}", format_shadowed_obl_list(&all_step)).unwrap();
    writeln!(out, "def initBranchObls (b : Fin {init_count_ty}) : List ShadowedObl :=\n  match b.val with").unwrap();
    for (bi, obls) in init_obls.iter().enumerate() {
        writeln!(out, "  | {bi} => {}", format_shadowed_obl_list(obls)).unwrap();
    }
    out.push_str("  | _ => []\n");
    writeln!(out, "def stepBranchObls (b : Fin {step_count_ty}) : List ShadowedObl :=\n  match b.val with").unwrap();
    for (bi, obls) in step_obls.iter().enumerate() {
        writeln!(out, "  | {bi} => {}", format_shadowed_obl_list(obls)).unwrap();
    }
    out.push_str("  | _ => []\n");
    writeln!(
        out,
        "theorem init_shadowed_ok : ∀ b : Fin {init_count_ty},\n\
         \x20 shadowedBranchOk b.val ({init_guard_expr}) (initBranchObls b) validatedInitShadowed = true := by decide\n\
         theorem step_shadowed_ok : ∀ b : Fin {step_count_ty},\n\
         \x20 shadowedBranchOk b.val ({step_guard_expr}) (stepBranchObls b) validatedStepShadowed = true := by decide"
    )
    .unwrap();
}

/// Caller-local naming, choice, and frame-condition adapters for
/// [`write_record_branch_and_model`].
pub(in crate::optimize::phase) struct RecordModelEmitConfig<'a> {
    pub(in crate::optimize::phase) params: &'a str,
    pub(in crate::optimize::phase) init_count_ty: &'a str,
    pub(in crate::optimize::phase) step_count_ty: &'a str,
    pub(in crate::optimize::phase) emit_branch_counts: bool,
    pub(in crate::optimize::phase) choice_ty: &'a str,
    pub(in crate::optimize::phase) init_fn: &'a str,
    pub(in crate::optimize::phase) seed_fn: &'a str,
    pub(in crate::optimize::phase) step_fn: &'a str,
    pub(in crate::optimize::phase) update_fn: &'a str,
    pub(in crate::optimize::phase) observe_fn: &'a str,
    pub(in crate::optimize::phase) init_observe_fn: &'a str,
    pub(in crate::optimize::phase) constraint_fn: &'a str,
    pub(in crate::optimize::phase) action_constraint_fn: &'a str,
    pub(in crate::optimize::phase) action_observe_fn: &'a str,
    pub(in crate::optimize::phase) model_name: &'a str,
    pub(in crate::optimize::phase) step_frame_clause: &'a str,
    pub(in crate::optimize::phase) constrained: bool,
}

fn write_record_semantics_and_atoms(out: &mut String, atoms: &[String], constrained: bool) {
    out.push_str(
        "\nabbrev KeyC (C V : Type) := KeyState C V PartialCount\n\
         abbrev LiveVec (V : Type) := Fin LiveLeafCount → Option V\n\
         structure Semantics (C V W : Type) where\n\
         \x20 defaultVal : V\n\
         \x20 test : Nat → KeyC C V → KeyC C V → LiveVec V → LiveVec V → W → Prop\n\
         \x20 value : Nat → KeyC C V → LiveVec V → V\n\
         \x20 initExpr : Nat → KeyC C V → LiveVec V → W → V\n\
         \x20 updateExpr : Nat → KeyC C V → KeyC C V → LiveVec V → LiveVec V → W → (Fin HiddenCount → V) → V\n\
         \x20 shadowedInit : Nat → Nat → KeyC C V → LiveVec V → W → V\n\
         \x20 shadowedStep : Nat → Nat → KeyC C V → KeyC C V → LiveVec V → LiveVec V → W → (Fin HiddenCount → V) → V\n\
         \x20 observe : Nat → KeyC C V → LiveVec V → Prop\n",
    );
    if constrained {
        out.push_str("  actionObserve : Nat → KeyC C V → KeyC C V → LiveVec V → LiveVec V → Prop\n");
    }
    out.push_str("  number : Int → V\n  string : String → V\n  boolean : Bool → V\n");
    for (i, atom) in atoms.iter().enumerate() {
        writeln!(out, "def atom{i}HIR : String := {}", literal(atom)).unwrap();
    }
    writeln!(out, "variable {RECORD_PARAMS}").unwrap();
}

const RECORD_PARAMS: &str = "{C V W : Type} (sem : Semantics C V W)";

/// Emit branch guard tables, validated shadowed-obligation proofs, transition
/// adapters, observations, and the `ErasureRule.RecordModel` instance shared
/// by standalone `GeneratedErasure` and sequential `DerivedState -> Erasure`.
pub(in crate::optimize::phase) fn write_record_branch_and_model(
    out: &mut String,
    prep: &PreparedRecordErasure<'_>,
    cfg: &RecordModelEmitConfig<'_>,
) {
    if cfg.emit_branch_counts {
        writeln!(out, "abbrev {} : Nat := {}", cfg.init_count_ty, prep.init_data.len()).unwrap();
        writeln!(out, "abbrev {} : Nat := {}", cfg.step_count_ty, prep.step_data.len()).unwrap();
    }
    writeln!(out, "def initGuardId (b : Fin {}) : Nat :=\n  match b.val with", cfg.init_count_ty).unwrap();
    for (i, b) in prep.init_data.iter().enumerate() {
        writeln!(out, "  | {i} => {}", b.guard_id).unwrap();
    }
    out.push_str("  | _ => 0\n");
    writeln!(out, "def stepGuardId (b : Fin {}) : Nat :=\n  match b.val with", cfg.step_count_ty).unwrap();
    for (i, b) in prep.step_data.iter().enumerate() {
        writeln!(out, "  | {i} => {}", b.guard_id).unwrap();
    }
    out.push_str("  | _ => 0\n");

    let init_obls: Vec<&[ShadowedOblSpec]> = prep.init_data.iter().map(|b| b.shadowed.as_slice()).collect();
    let step_obls: Vec<&[ShadowedOblSpec]> = prep.step_data.iter().map(|b| b.shadowed.as_slice()).collect();
    write_shadowed_obligation_tables(out, cfg.init_count_ty, cfg.step_count_ty, "initGuardId b", "stepGuardId b", &init_obls, &step_obls);

    let p = cfg.params;
    writeln!(
        out,
        "def {} {p} (c : KeyC C V) (lvc : LiveVec V) (choice : Fin {} × W) : Prop :=\n  sem.test (initGuardId choice.1) c c lvc lvc choice.2",
        cfg.init_fn, cfg.init_count_ty
    )
    .unwrap();
    writeln!(
        out,
        "def {} {p} (c : KeyC C V) (lvc : LiveVec V) (choice : Fin {} × W) : Fin HiddenCount → V :=\n  match choice.1.val with",
        cfg.seed_fn, cfg.init_count_ty
    )
    .unwrap();
    for (i, b) in prep.init_data.iter().enumerate() {
        writeln!(out, "  | {i} => {}", b.update).unwrap();
    }
    out.push_str("  | _ => fun _ => sem.defaultVal\n");

    writeln!(
        out,
        "def {} {p} (c d : KeyC C V) (lvc lvd : LiveVec V) (choice : Fin {} × W) : Prop :=\n  sem.test (stepGuardId choice.1) c d lvc lvd choice.2{}",
        cfg.step_fn, cfg.step_count_ty, cfg.step_frame_clause
    )
    .unwrap();
    writeln!(
        out,
        "def {} {p} (c d : KeyC C V) (lvc lvd : LiveVec V) (choice : Fin {} × W) (h : Fin HiddenCount → V) : Fin HiddenCount → V :=\n  match choice.1.val with",
        cfg.update_fn, cfg.step_count_ty
    )
    .unwrap();
    for (i, b) in prep.step_data.iter().enumerate() {
        writeln!(out, "  | {i} => {}", b.update).unwrap();
    }
    out.push_str("  | _ => fun _ => sem.defaultVal\n");

    let join_conj = |parts: &[String]| if parts.is_empty() { "True".into() } else { parts.join(" ∧ ") };
    writeln!(out, "def {} {p} (c : KeyC C V) (lvc : LiveVec V) : Prop := {}", cfg.observe_fn, join_conj(&prep.observations)).unwrap();
    if cfg.constrained {
        writeln!(out, "def {} {p} (c : KeyC C V) (lvc : LiveVec V) : Prop := {}", cfg.init_observe_fn, join_conj(&prep.init_obs)).unwrap();
        writeln!(out, "def {} {p} (c : KeyC C V) (lvc : LiveVec V) : Prop := {}", cfg.constraint_fn, join_conj(&prep.constraints)).unwrap();
        writeln!(
            out,
            "def {} {p} (c d : KeyC C V) (lvc lvd : LiveVec V) : Prop := {}",
            cfg.action_constraint_fn,
            join_conj(&prep.action_constraints)
        )
        .unwrap();
        writeln!(out, "def {} {p} (c d : KeyC C V) (lvc lvd : LiveVec V) : Prop := {}", cfg.action_observe_fn, join_conj(&prep.action_obs))
            .unwrap();
    }

    writeln!(
        out,
        "abbrev {} (W : Type) := (Fin {} × W) ⊕ (Fin {} × W)\n\
         def {} : ErasureRule.RecordModel C V ({} W) PartialCount WholeHidden LiveLeafCount HiddenCount where\n\
         \x20 defaultVal := sem.defaultVal\n\
         \x20 partialSchema := partialSchema\n\
         \x20 liveOrigin := liveOrigin\n\
         \x20 liveSlot := liveSlot\n\
         \x20 slotOrigin := slotOrigin\n\
         \x20 wholeSlot := wholeSlot\n\
         \x20 deadSlot := deadSlot\n\
         \x20 schemaWellFormed := schema_well_formed\n\
         \x20 liveOriginValid := live_origin_valid\n\
         \x20 liveSlotComplete := live_slot_complete\n\
         \x20 slotOriginValid := slot_origin_valid\n\
         \x20 wholeSlotValid := whole_slot_valid\n\
         \x20 deadSlotComplete := dead_slot_complete\n\
         \x20 initial := fun c lvc ch => match ch with | .inl w => {} sem c lvc w | .inr _ => False\n\
         \x20 seed := fun c lvc ch => match ch with | .inl w => {} sem c lvc w | .inr _ => fun _ => sem.defaultVal\n\
         \x20 step := fun c d lvc lvd ch => match ch with | .inl _ => False | .inr w => {} sem c d lvc lvd w\n\
         \x20 update := fun c d lvc lvd ch h => match ch with | .inl _ => h | .inr w => {} sem c d lvc lvd w h\n\
         \x20 validatedInitShadowed := validatedInitShadowed\n\
         \x20 validatedStepShadowed := validatedStepShadowed\n\
         \x20 initBranchId := fun ch => match ch with | .inl w => w.1.val | .inr _ => 0\n\
         \x20 initBranchGuard := fun ch => match ch with | .inl w => initGuardId w.1 | .inr _ => 0\n\
         \x20 initBranchObls := fun ch => match ch with | .inl w => initBranchObls w.1 | .inr _ => []\n\
         \x20 stepBranchId := fun ch => match ch with | .inl _ => 0 | .inr w => w.1.val\n\
         \x20 stepBranchGuard := fun ch => match ch with | .inl _ => 0 | .inr w => stepGuardId w.1\n\
         \x20 stepBranchObls := fun ch => match ch with | .inl _ => [] | .inr w => stepBranchObls w.1\n\
         \x20 initShadowedEval := fun c lvc ch g tid => match ch with | .inl w => sem.shadowedInit g tid c lvc w.2 | .inr _ => sem.defaultVal\n\
         \x20 stepShadowedEval := fun c d lvc lvd ch h g tid => match ch with | .inl _ => sem.defaultVal | .inr w => sem.shadowedStep g tid c d lvc lvd w.2 h\n\
         \x20 initShadowedOk := fun _ _ ch hi => match ch with | .inl w => init_shadowed_ok w.1 | .inr _ => False.elim hi\n\
         \x20 stepShadowedOk := fun _ _ _ _ ch hs => match ch with | .inl _ => False.elim hs | .inr w => step_shadowed_ok w.1\n\
         \x20 observe := {} sem",
        cfg.choice_ty,
        cfg.init_count_ty,
        cfg.step_count_ty,
        cfg.model_name,
        cfg.choice_ty,
        cfg.init_fn,
        cfg.seed_fn,
        cfg.step_fn,
        cfg.update_fn,
        cfg.observe_fn,
    )
    .unwrap();
    if cfg.constrained {
        writeln!(
            out,
            "  initObserve := {} sem\n\
             \x20 constraint := {} sem\n\
             \x20 actionConstraint := {} sem\n\
             \x20 actionObserve := {} sem",
            cfg.init_observe_fn, cfg.constraint_fn, cfg.action_constraint_fn, cfg.action_observe_fn
        )
        .unwrap();
    }
}

const RECORD_MODEL_EXTRA_DECLS: &str = "\
theorem schema_invariant {s : RawState C V PartialCount WholeHidden}
    (hr : Reachable (model sem).rawConcrete s) : (model sem).schemaValid s :=
  (model sem).schema_invariant hr
theorem project_reconstruct {k : KeyC C V} (hk : (model sem).keyValid k) (h : Fin HiddenCount → V) :
    (model sem).projectRaw ((model sem).mkRaw k h) = k :=
  (model sem).project_reconstruct hk h
theorem reconstruct_project_valid (s : (model sem).ValidState) :
    (model sem).reconstructRecs (project sem s).projRecs ((model sem).extractHidden s.val) = s.val.recs :=
  (model sem).reconstruct_project_valid s
theorem extract_reconstruct {k : KeyC C V} (hk : (model sem).keyValid k) (h : Fin HiddenCount → V) :
    (model sem).extractHidden ((model sem).mkRaw k h) = h :=
  (model sem).extract_reconstruct hk h
theorem live_sibling_reads_original (s : (model sem).ValidState) :
    (model sem).readLive (project sem s).projRecs = (model sem).readLive s.val.recs :=
  (model sem).live_sibling_reads_original s
theorem domain_preserved (s : (model sem).ValidState) (r : Fin PartialCount) (p : FieldPath) :
    (s.val.recs r).domAt p = (partialSchema r).keysAt p :=
  (model sem).domain_preserved s r p
theorem shadowed_init_defined (s : (model sem).ValidState) (w : Fin InitCount × W)
    (hi : initial sem (project sem s) ((model sem).readLive s.val.recs) w) :
    allDefined ((model sem).initShadowed (project sem s) ((model sem).readLive s.val.recs) (.inl w)) :=
  (model sem).shadowed_init_defined s (.inl w) hi
theorem shadowed_step_defined (s t : (model sem).ValidState) (w : Fin StepCount × W)
    (hs : step sem (project sem s) (project sem t) ((model sem).readLive s.val.recs) ((model sem).readLive t.val.recs) w) :
    allDefined ((model sem).stepShadowed (project sem s) (project sem t) ((model sem).readLive s.val.recs) ((model sem).readLive t.val.recs) (.inr w) ((model sem).extractHidden s.val)) :=
  (model sem).shadowed_step_defined s t (.inr w) hs
theorem raw_optimization_correct :
    (∀ s, Reachable (model sem).rawConcrete s → (model sem).rawConcrete.safe s) ↔
    (∀ a, Reachable (after sem) a → (after sem).safe a) :=
  (model sem).raw_optimization_correct
theorem project_equivariant {G : Type} (actC : G → C → C) (actV : G → V → V)
    (g : G) (s : (model sem).ValidState) :
    project sem ((model sem).actValid actC actV g s) = RecordModel.actKey actC actV g (project sem s) :=
  (model sem).project_equivariant actC actV g s
theorem reduced_automorphism_of_concrete {G : Type} (actC : G → C → C) (actV : G → V → V)
    (g : G)
    (hInit : ∀ s : (model sem).ValidState, (before sem).initial s → (before sem).initial ((model sem).actValid actC actV g s))
    (hNext : ∀ s t : (model sem).ValidState, (before sem).next s t →
      (before sem).next ((model sem).actValid actC actV g s) ((model sem).actValid actC actV g t))
    (hSafe : ∀ s : (model sem).ValidState, (before sem).safe ((model sem).actValid actC actV g s) ↔ (before sem).safe s) :
    (∀ k, (after sem).initial k → (after sem).initial (RecordModel.actKey actC actV g k)) ∧
    (∀ k l, (after sem).next k l → (after sem).next (RecordModel.actKey actC actV g k) (RecordModel.actKey actC actV g l)) ∧
    (∀ k, (model sem).keyValid k → ((after sem).safe (RecordModel.actKey actC actV g k) ↔ (after sem).safe k)) :=
  (model sem).reduced_automorphism_of_concrete actC actV g hInit hNext hSafe
";

pub(in crate::optimize::phase) const RECORD_MODEL_SCHEMA_AXIOMS: &[&str] = &[
    "schema_well_formed",
    "live_origin_valid",
    "live_slot_complete",
    "slot_origin_valid",
    "whole_slot_valid",
    "dead_slot_complete",
    "init_shadowed_ok",
    "step_shadowed_ok",
    "schema_invariant",
    "project_reconstruct",
    "reconstruct_project_valid",
    "extract_reconstruct",
    "live_sibling_reads_original",
    "domain_preserved",
    "shadowed_init_defined",
    "shadowed_step_defined",
];

const RECORD_MODEL_EXTRA_AXIOMS: &[&str] = &[
    "schema_well_formed",
    "live_origin_valid",
    "live_slot_complete",
    "slot_origin_valid",
    "whole_slot_valid",
    "dead_slot_complete",
    "init_shadowed_ok",
    "step_shadowed_ok",
    "schema_invariant",
    "project_reconstruct",
    "reconstruct_project_valid",
    "extract_reconstruct",
    "live_sibling_reads_original",
    "domain_preserved",
    "shadowed_init_defined",
    "shadowed_step_defined",
    "raw_optimization_correct",
    "project_equivariant",
    "reduced_automorphism_of_concrete",
];

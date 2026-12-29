//! Lean `GeneratedErasure` certificate emitter for whole-variable and
//! fixed-schema record-field erasure.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;
use std::sync::Arc;

use crate::{builtins::Builtin as B, hir::*, optimize::lean::literal, Program};

use super::super::{variable, Branch, CheckSpec, OpenCert};
use super::record_fields::{
    branch_record_binding, build_narrowed_record_assign, collect_reads, extract_var_field_read, is_var_field_read, rewrite_record_domains,
    HiddenSlot, PartialRecordPlan, ReadCoord, RecordBranchBinding,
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
}

pub(in crate::optimize::phase) struct Emitter<'a> {
    pub(in crate::optimize::phase) program: &'a Program,
    pub(in crate::optimize::phase) omitted_whole: &'a [VarId],
    pub(in crate::optimize::phase) partial: &'a BTreeMap<VarId, PartialRecordPlan>,
    pub(in crate::optimize::phase) schemas: BTreeMap<VarId, BTreeSet<Arc<str>>>,
    pub(in crate::optimize::phase) slots: Vec<HiddenSlot>,
    pub(in crate::optimize::phase) opaque_vars: &'a HashMap<DefId, Option<BTreeSet<VarId>>>,
    pub(in crate::optimize::phase) atoms: Vec<String>,
}

impl<'a> Emitter<'a> {
    pub(in crate::optimize::phase) fn new(
        program: &'a Program,
        omitted_whole: &'a [VarId],
        partial: &'a BTreeMap<VarId, PartialRecordPlan>,
        all_schemas: &BTreeMap<VarId, BTreeSet<Arc<str>>>,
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
            schemas.insert(v, plan.schema.clone());
            for f in &plan.dead_fields {
                slots.push(HiddenSlot::RecordField(v, f.clone()));
            }
        }
        Self { program, omitted_whole, partial, schemas, slots, opaque_vars, atoms: Vec::new() }
    }

    pub(super) fn slot_name(&self, slot: &HiddenSlot) -> String {
        match slot {
            HiddenSlot::WholeVar(v) => self.program.vars[v.idx()].name.to_string(),
            HiddenSlot::RecordField(v, f) => format!("{}.{f}", self.program.vars[v.idx()].name),
        }
    }

    pub(super) fn independent(&self, e: &Expr) -> bool {
        let mut reads = BTreeSet::new();
        if !collect_reads(e, &self.schemas, self.opaque_vars, true, &mut reads) {
            return false;
        }
        for r in reads {
            match r {
                ReadCoord::Whole(v) => {
                    if self.omitted_whole.contains(&v) || self.partial.contains_key(&v) {
                        return false;
                    }
                }
                ReadCoord::Field(v, f) => {
                    if self.omitted_whole.contains(&v) || self.partial.get(&v).is_some_and(|p| p.dead_fields.contains(&f)) {
                        return false;
                    }
                }
            }
        }
        true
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
            _ if primed && extract_var_field_read(rhs).is_some() => {
                let (u, f) = extract_var_field_read(rhs).unwrap();
                if let Some(i) = self.slots.iter().position(|s| *s == HiddenSlot::RecordField(u, f.clone())) {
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

    /// Resolve scratch assignments, classify each hidden slot as framed or
    /// assigned, narrow retained record assignments, rewrite frames/domains,
    /// and intern the reduced branch guard shared by safety and temporal erasure.
    pub(in crate::optimize::phase) fn prepare_branch(&mut self, b: &Branch, primed: bool) -> Option<ProjectedBranch> {
        let (eff_terms, resolved_rhs) =
            if primed { resolve_branch_scratch(b, self.omitted_whole)? } else { (b.terms.clone(), BTreeMap::new()) };
        let eff_branch = Branch { bounds: b.bounds.clone(), terms: eff_terms };
        let mut partial_bindings = BTreeMap::new();
        for (&v, plan) in self.partial {
            partial_bindings.insert(v, branch_record_binding(&eff_branch, v, &plan.schema, primed)?);
        }

        let mut slot_bindings = Vec::with_capacity(self.slots.len());
        for slot in &self.slots {
            let binding = match slot {
                HiddenSlot::WholeVar(v) => {
                    if let Some(rhs) = resolved_rhs.get(v) {
                        ProjectedSlot::Assign(rhs.clone())
                    } else if let Some(schema) = self.schemas.get(v) {
                        match branch_record_binding(&eff_branch, *v, schema, primed)? {
                            RecordBranchBinding::Unchanged => ProjectedSlot::Frame,
                            RecordBranchBinding::Assign { term_idx, .. } => {
                                let ExprKind::Builtin { op: B::Eq, args } = &*eff_branch.terms[term_idx].kind else {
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
                HiddenSlot::RecordField(v, field) => match &partial_bindings[v] {
                    RecordBranchBinding::Unchanged => ProjectedSlot::Frame,
                    RecordBranchBinding::Assign { decomposed, .. } => {
                        let rhs = decomposed.fields.get(field)?;
                        if primed && is_var_field_read(rhs, Some(*v), field) {
                            ProjectedSlot::Frame
                        } else {
                            ProjectedSlot::Assign(rhs.clone())
                        }
                    }
                },
            };
            slot_bindings.push(binding);
        }

        let mut terms = Vec::new();
        for term in &eff_branch.terms {
            match &*term.kind {
                ExprKind::Builtin { op: B::Eq, args }
                    if args.len() == 2 && variable(&args[0], primed).is_some_and(|v| self.omitted_whole.contains(&v)) => {}
                ExprKind::Builtin { op: B::Eq, args }
                    if args.len() == 2 && variable(&args[0], primed).is_some_and(|v| self.partial.contains_key(&v)) =>
                {
                    let v = variable(&args[0], primed)?;
                    let plan = &self.partial[&v];
                    let RecordBranchBinding::Assign { decomposed, .. } = &partial_bindings[&v] else {
                        return None;
                    };
                    if !plan.live_fields.iter().all(|f| self.independent(&decomposed.fields[f])) {
                        return None;
                    }
                    let narrowed = build_narrowed_record_assign(plan, decomposed, primed, term.span);
                    terms.push(rewrite_record_domains(&narrowed, &self.schemas));
                }
                ExprKind::Builtin { op: B::Unchanged, args } if primed && args.len() == 1 => {
                    terms.push(Expr::new(ExprKind::Builtin { op: B::Unchanged, args: vec![self.frame(&args[0])?] }, term.span));
                }
                _ => {
                    if !self.independent(term) {
                        return None;
                    }
                    terms.push(rewrite_record_domains(term, &self.schemas));
                }
            }
        }
        if !eff_branch.bounds.iter().all(|bnd| self.independent(&bnd.set)) {
            return None;
        }
        let rewritten_bounds: Vec<Bound> = eff_branch
            .bounds
            .iter()
            .map(|bnd| Bound { vars: bnd.vars.clone(), set: rewrite_record_domains(&bnd.set, &self.schemas) })
            .collect();
        let guard_id = self.hidden_atom(format!("bounds: {rewritten_bounds:#?}\nterms: {terms:#?}"));
        let rewritten_branch = Branch { bounds: rewritten_bounds, terms };
        Some(ProjectedBranch { eff_branch, rewritten_branch, guard_id, slot_bindings })
    }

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
        let mut update = "fun i => match i.val with\n".to_owned();
        for (i, value) in values.iter().enumerate() {
            writeln!(update, "    | {i} => {value}").unwrap();
        }
        // Unreachable for `Fin HiddenCount`; avoids a dependent match without
        // introducing an inhabitant or correctness premise.
        writeln!(update, "    | _ => {}", values[0]).unwrap();
        Some((format!("sem.test {} c {d} choice.2", proj.guard_id), update))
    }

    pub(in crate::optimize::phase) fn emit(&mut self, initial: &[Branch], steps: &[Branch], spec: CheckSpec<'_>) -> Option<OpenCert> {
        if self.slots.is_empty() {
            return None;
        }
        let initial = initial.iter().map(|b| self.branch(b, false)).collect::<Option<Vec<_>>>()?;
        let steps = steps.iter().map(|b| self.branch(b, true)).collect::<Option<Vec<_>>>()?;
        let observations = spec.invariants.iter().map(|e| Some(format!("sem.observe {} c", self.atom(e)?))).collect::<Option<Vec<_>>>()?;
        let init_obs = spec.init_props.iter().map(|e| Some(format!("sem.observe {} c", self.atom(e)?))).collect::<Option<Vec<_>>>()?;
        let constraints = spec.constraints.iter().map(|e| Some(format!("sem.observe {} c", self.atom(e)?))).collect::<Option<Vec<_>>>()?;
        let action_constraints =
            spec.action_constraints.iter().map(|e| Some(format!("sem.actionObserve {} c d", self.atom(e)?))).collect::<Option<Vec<_>>>()?;
        let action_obs =
            spec.action_props.iter().map(|e| Some(format!("sem.actionObserve {} c d", self.atom(e)?))).collect::<Option<Vec<_>>>()?;
        let constrained = spec.is_constrained();
        let count = self.slots.len();
        let mut out = String::from(include_str!("../../ErasureCertificate.lean"));
        out.push_str("\nnamespace TlxOptimization.GeneratedErasure\nopen TlxOptimization ErasureRule\nnoncomputable section\nset_option linter.unusedVariables false\n");
        writeln!(out, "abbrev HiddenCount : Nat := {count}").unwrap();
        if constrained {
            out.push_str("\nstructure Semantics (C V W : Type) where\n  test : Nat → C → C → W → Prop\n  value : Nat → C → V\n  initExpr : Nat → C → W → V\n  updateExpr : Nat → C → C → W → (Fin HiddenCount → V) → V\n  observe : Nat → C → Prop\n  actionObserve : Nat → C → C → Prop\n  number : Int → V\n  string : String → V\n  boolean : Bool → V\n");
        } else {
            out.push_str("\nstructure Semantics (C V W : Type) where\n  test : Nat → C → C → W → Prop\n  value : Nat → C → V\n  initExpr : Nat → C → W → V\n  updateExpr : Nat → C → C → W → (Fin HiddenCount → V) → V\n  observe : Nat → C → Prop\n  number : Int → V\n  string : String → V\n  boolean : Bool → V\n");
        }
        for (i, atom) in self.atoms.iter().enumerate() {
            writeln!(out, "def atom{i}HIR : String := {}", literal(atom)).unwrap();
        }
        let params = "{C V W : Type} (sem : Semantics C V W)";
        writeln!(out, "variable {params}").unwrap();
        for (name, primed, branches) in [("initial", false, &initial), ("step", true, &steps)] {
            let d = if primed { "d" } else { "" };
            writeln!(out, "def {name} {params} (c {d} : C) (choice : Nat × W) : Prop :=\n  match choice.1 with").unwrap();
            for (i, (guard, _)) in branches.iter().enumerate() {
                writeln!(out, "  | {i} => {guard}").unwrap();
            }
            out.push_str("  | _ => False\n");
            let name = if primed { "update" } else { "seed" };
            let hidden = if primed { "(h : Fin HiddenCount → V)" } else { "" };
            writeln!(out, "def {name} {params} (c {d} : C) (choice : Nat × W) {hidden} : Fin HiddenCount → V :=\n  match choice.1 with")
                .unwrap();
            for (i, (_, update)) in branches.iter().enumerate() {
                writeln!(out, "  | {i} => {update}").unwrap();
            }
            out.push_str("  | _ => fun _ => sem.boolean false\n");
        }
        let join_conj = |parts: &[String]| if parts.is_empty() { "True".into() } else { parts.join(" ∧ ") };
        writeln!(out, "def observe {params} (c : C) : Prop := {}", join_conj(&observations)).unwrap();
        if constrained {
            writeln!(out, "def initObserve {params} (c : C) : Prop := {}", join_conj(&init_obs)).unwrap();
            writeln!(out, "def constraint {params} (c : C) : Prop := {}", join_conj(&constraints)).unwrap();
            writeln!(out, "def actionConstraint {params} (c d : C) : Prop := {}", join_conj(&action_constraints)).unwrap();
            writeln!(out, "def actionObserve {params} (c d : C) : Prop := {}", join_conj(&action_obs)).unwrap();
        }
        out.push_str("def model : ErasureRule.Model C (Fin HiddenCount → V) (Nat × W) where\n");
        for field in ["initial", "seed", "step", "update", "observe"] {
            writeln!(out, "  {field} := @{field} C V W sem").unwrap();
        }
        if constrained {
            for field in ["initObserve", "constraint", "actionConstraint", "actionObserve"] {
                writeln!(out, "  {field} := @{field} C V W sem").unwrap();
            }
        }
        let extra = "theorem project_equivariant {G : Type} (actC : G → C → C) (actH : G → (Fin HiddenCount → V) → (Fin HiddenCount → V))\n\
             \x20   (g : G) (s : C × (Fin HiddenCount → V)) :\n\
             \x20   project sem (actC g s.1, actH g s.2) = actC g (project sem s) :=\n\
             \x20 (model sem).project_equivariant actC actH g s\n\
             theorem reduced_automorphism_of_concrete {G : Type} (actC : G → C → C) (actH : G → (Fin HiddenCount → V) → (Fin HiddenCount → V))\n\
             \x20   (g : G)\n\
             \x20   (hInit : ∀ s, (before sem).initial s → (before sem).initial (actC g s.1, actH g s.2))\n\
             \x20   (hNext : ∀ s t, (before sem).next s t → (before sem).next (actC g s.1, actH g s.2) (actC g t.1, actH g t.2))\n\
             \x20   (hSafe : ∀ s, (before sem).safe (actC g s.1, actH g s.2) ↔ (before sem).safe s) :\n\
             \x20   (∀ c, (after sem).initial c → (after sem).initial (actC g c)) ∧\n\
             \x20   (∀ c d, (after sem).next c d → (after sem).next (actC g c) (actC g d)) ∧\n\
             \x20   (∀ c, (after sem).safe (actC g c) ↔ (after sem).safe c) :=\n\
             \x20 (model sem).reduced_automorphism_of_concrete actC actH (fun _ => sem.boolean false) g hInit hNext hSafe\n";
        Some(
            OpenCert::standard(out, "GeneratedErasure", "C × (Fin HiddenCount → V)", constrained)
                .with_extra(extra, &["project_equivariant", "reduced_automorphism_of_concrete"]),
        )
    }
}

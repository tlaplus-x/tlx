//! Lean `GeneratedErasure` certificate emitter for whole-variable and
//! fixed-schema record-field erasure.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;
use std::sync::Arc;

use crate::{builtins::Builtin as B, hir::*, optimize::lean::literal, Program};

use super::super::{variable, Branch, CheckSpec, OpenCert};
use super::record_fields::{
    branch_record_binding, build_narrowed_record_assign, collect_reads, extract_var_field_read, rewrite_record_domains, HiddenSlot,
    PartialRecordPlan, ReadCoord, RecordBranchBinding,
};
use super::{branch_hidden_binding, HiddenBinding};

pub(super) struct Emitter<'a> {
    program: &'a Program,
    omitted_whole: &'a [VarId],
    partial: &'a BTreeMap<VarId, PartialRecordPlan>,
    schemas: BTreeMap<VarId, BTreeSet<Arc<str>>>,
    slots: Vec<HiddenSlot>,
    opaque_vars: &'a HashMap<DefId, Option<BTreeSet<VarId>>>,
    atoms: Vec<String>,
}

impl<'a> Emitter<'a> {
    pub(super) fn new(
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

    fn slot_name(&self, slot: &HiddenSlot) -> String {
        match slot {
            HiddenSlot::WholeVar(v) => self.program.vars[v.idx()].name.to_string(),
            HiddenSlot::RecordField(v, f) => format!("{}.{f}", self.program.vars[v.idx()].name),
        }
    }

    fn independent(&self, e: &Expr) -> bool {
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

    fn atom(&mut self, e: &Expr) -> Option<usize> {
        if !self.independent(e) {
            return None;
        }
        let rewritten = rewrite_record_domains(e, &self.schemas);
        let id = self.atoms.len();
        self.atoms.push(format!("{rewritten:#?}"));
        Some(id)
    }

    fn hidden_atom(&mut self, desc: String) -> usize {
        let id = self.atoms.len();
        self.atoms.push(desc);
        id
    }

    fn frame(&self, e: &Expr) -> Option<Expr> {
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

    fn branch(&mut self, b: &Branch, primed: bool) -> Option<(String, String)> {
        let mut partial_bindings = BTreeMap::new();
        for (&v, plan) in self.partial {
            partial_bindings.insert(v, branch_record_binding(b, v, &plan.schema, primed)?);
        }

        let mut values = Vec::with_capacity(self.slots.len());
        let slots = self.slots.clone();
        for (slot_idx, slot) in slots.iter().enumerate() {
            let val = match slot {
                HiddenSlot::WholeVar(v) => {
                    if let Some(schema) = self.schemas.get(v).cloned() {
                        match branch_record_binding(b, *v, &schema, primed)? {
                            RecordBranchBinding::Unchanged => format!("h ⟨{slot_idx}, by decide⟩"),
                            RecordBranchBinding::Assign { term_idx, .. } => {
                                let ExprKind::Builtin { op: B::Eq, args } = &*b.terms[term_idx].kind else {
                                    return None;
                                };
                                self.transfer_rhs(slot, &args[1], primed)?
                            }
                        }
                    } else {
                        match branch_hidden_binding(b, *v, primed)? {
                            HiddenBinding::Unchanged => format!("h ⟨{slot_idx}, by decide⟩"),
                            HiddenBinding::Assign { rhs, .. } => self.transfer_rhs(slot, &rhs, primed)?,
                        }
                    }
                }
                HiddenSlot::RecordField(v, field) => match &partial_bindings[v] {
                    RecordBranchBinding::Unchanged => format!("h ⟨{slot_idx}, by decide⟩"),
                    RecordBranchBinding::Assign { decomposed, .. } => {
                        let rhs = decomposed.fields.get(field)?;
                        self.transfer_rhs(slot, rhs, primed)?
                    }
                },
            };
            values.push(val);
        }

        let mut terms = Vec::new();
        for term in &b.terms {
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
        if !b.bounds.iter().all(|bnd| self.independent(&bnd.set)) {
            return None;
        }
        let rewritten_bounds: Vec<Bound> =
            b.bounds.iter().map(|bnd| Bound { vars: bnd.vars.clone(), set: rewrite_record_domains(&bnd.set, &self.schemas) }).collect();
        let id = self.atoms.len();
        self.atoms.push(format!("bounds: {rewritten_bounds:#?}\nterms: {terms:#?}"));
        let d = if primed { "d" } else { "c" };
        let mut update = "fun i => match i.val with\n".to_owned();
        for (i, value) in values.iter().enumerate() {
            writeln!(update, "    | {i} => {value}").unwrap();
        }
        // Unreachable for `Fin HiddenCount`; avoids a dependent match without
        // introducing an inhabitant or correctness premise.
        writeln!(update, "    | _ => {}", values[0]).unwrap();
        Some((format!("sem.test {id} c {d} choice.2"), update))
    }

    pub(super) fn emit(&mut self, initial: &[Branch], steps: &[Branch], spec: CheckSpec<'_>) -> Option<OpenCert> {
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
        let mut tail = String::new();
        tail.push_str("def before := (model sem).concrete\ndef after := (model sem).reduced\ndef project := (model sem).project\n");
        tail.push_str("theorem certificate : Certificate (before sem) (after sem) (project sem) := (model sem).certificate\n");
        tail.push_str("theorem optimization_correct :\n  (∀ s, Reachable (before sem) s → (before sem).safe s) ↔\n  (∀ a, Reachable (after sem) a → (after sem).safe a) := (model sem).optimization_correct\n");
        tail.push_str("theorem specification_correct :\n  (∀ s, Reachable (withStuttering (before sem)) s → (before sem).safe s) ↔\n  (∀ a, Reachable (withStuttering (after sem)) a → (after sem).safe a) := (model sem).specification_correct\n");
        tail.push_str("theorem counterexample_lifts {a} (ha : Reachable (after sem) a) (bad : ¬ (after sem).safe a) :\n  ∃ s, Reachable (before sem) s ∧ project sem s = a ∧ ¬ (before sem).safe s := (model sem).counterexample_lifts ha bad\n");
        tail.push_str("theorem deadlock_preserved (s : C × (Fin HiddenCount → V)) :\n  (¬ ∃ t, (before sem).next s t) ↔ (¬ ∃ a, (after sem).next (project sem s) a) := (model sem).deadlock_preserved s\n");
        tail.push_str("theorem project_equivariant {G : Type} (actC : G → C → C) (actH : G → (Fin HiddenCount → V) → (Fin HiddenCount → V))\n    (g : G) (s : C × (Fin HiddenCount → V)) :\n    project sem (actC g s.1, actH g s.2) = actC g (project sem s) :=\n  (model sem).project_equivariant actC actH g s\n");
        tail.push_str("theorem reduced_automorphism_of_concrete {G : Type} (actC : G → C → C) (actH : G → (Fin HiddenCount → V) → (Fin HiddenCount → V))\n    (g : G)\n    (hInit : ∀ s, (before sem).initial s → (before sem).initial (actC g s.1, actH g s.2))\n    (hNext : ∀ s t, (before sem).next s t → (before sem).next (actC g s.1, actH g s.2) (actC g t.1, actH g t.2))\n    (hSafe : ∀ s, (before sem).safe (actC g s.1, actH g s.2) ↔ (before sem).safe s) :\n    (∀ c, (after sem).initial c → (after sem).initial (actC g c)) ∧\n    (∀ c d, (after sem).next c d → (after sem).next (actC g c) (actC g d)) ∧\n    (∀ c, (after sem).safe (actC g c) ↔ (after sem).safe c) :=\n  (model sem).reduced_automorphism_of_concrete actC actH (fun _ => sem.boolean false) g hInit hNext hSafe\n");
        for theorem in [
            "certificate",
            "optimization_correct",
            "specification_correct",
            "counterexample_lifts",
            "deadlock_preserved",
            "project_equivariant",
            "reduced_automorphism_of_concrete",
        ] {
            writeln!(tail, "#print axioms {theorem}").unwrap();
        }
        Some(OpenCert::new(out, &tail, "GeneratedErasure", constrained, false, false))
    }
}

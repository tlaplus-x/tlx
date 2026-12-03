/- Emerson–Sistla equivariant temporal symmetry algebra built directly over
`TlxOptimization.EquivRule.OrbitQuotient`.

Given an equivariant `OrbitQuotient sizes S` together with equivariant temporal
state atoms, action atoms, and individual weak/strong fairness obligations
(`WF`/`SF`), this module proves:
- constructive `G`-invariance of `fairEnabled` (both graph-step enabledness
  `∃ t, admittedOrStutter s t ∧ fairTaken k s t` and raw action enabledness
  `∃ t, fairTaken k s t`, plus explicit equivariant enabled predicates),
- forward projection (`trace_projects`) and backward lifting
  (`quotient_trace_lifts`) of infinite stuttering-closed admitted fair traces,
- full LTL verdict equivalence (`temporal_optimization_correct`) between
  concrete fair traces and action-labeled quotient fair traces, and
- finite-orbit concrete lasso lifting (`quotient_lasso_lifts`) via a core
  Lean 4 list pigeonhole theorem (with `orbit_finite` proving every orbit has
  a finite cover), certifying that unrolling a quotient lasso at most
  `orbit_cover.length` times closes a genuine concrete fair lasso in `S`. -/
set_option autoImplicit false
namespace TlxOptimization.TemporalSymRule
open TlxOptimization EquivRule
noncomputable section

/-- Propositional LTL formulas over indexed state and action atoms. -/
inductive LtlFormula (numState numAction : Nat) where
  | true_
  | false_
  | state (i : Fin numState)
  | action (j : Fin numAction)
  | not_ (φ : LtlFormula numState numAction)
  | and_ (φ ψ : LtlFormula numState numAction)
  | or_ (φ ψ : LtlFormula numState numAction)
  | always (φ : LtlFormula numState numAction)
  | eventually (φ : LtlFormula numState numAction)

/-- Evaluate an `LtlFormula` at position `n` along a trace `σ`, parameterized by
state-atom truth at each step and action-atom truth at each step index. -/
def evalLtlAt {numState numAction : Nat}
    (st : Fin numState → Nat → Prop) (act : Fin numAction → Nat → Prop) :
    LtlFormula numState numAction → Nat → Prop
  | .true_, _ => True
  | .false_, _ => False
  | .state i, n => st i n
  | .action j, n => act j n
  | .not_ φ, n => ¬ evalLtlAt st act φ n
  | .and_ φ ψ, n => evalLtlAt st act φ n ∧ evalLtlAt st act ψ n
  | .or_ φ ψ, n => evalLtlAt st act φ n ∨ evalLtlAt st act ψ n
  | .always φ, n => ∀ m, n ≤ m → evalLtlAt st act φ m
  | .eventually φ, n => ∃ m, n ≤ m ∧ evalLtlAt st act φ m

theorem evalLtlAt_iff_of_equiv {numState numAction : Nat}
    {st1 st2 : Fin numState → Nat → Prop} {act1 act2 : Fin numAction → Nat → Prop}
    (hst : ∀ i k, st1 i k ↔ st2 i k) (hact : ∀ j k, act1 j k ↔ act2 j k) :
    ∀ (φ : LtlFormula numState numAction) (n : Nat),
      evalLtlAt st1 act1 φ n ↔ evalLtlAt st2 act2 φ n
  | .true_, _ => Iff.rfl
  | .false_, _ => Iff.rfl
  | .state i, n => hst i n
  | .action j, n => hact j n
  | .not_ φ, n => not_congr (evalLtlAt_iff_of_equiv hst hact φ n)
  | .and_ φ ψ, n => and_congr (evalLtlAt_iff_of_equiv hst hact φ n) (evalLtlAt_iff_of_equiv hst hact ψ n)
  | .or_ φ ψ, n => or_congr (evalLtlAt_iff_of_equiv hst hact φ n) (evalLtlAt_iff_of_equiv hst hact ψ n)
  | .always φ, _ =>
      forall_congr' fun m => imp_congr_right fun _ => evalLtlAt_iff_of_equiv hst hact φ m
  | .eventually φ, _ =>
      exists_congr fun m => and_congr_right fun _ => evalLtlAt_iff_of_equiv hst hact φ m

/-- Action- and fairness-atom truth values recorded on a single quotient edge
(matching `LiveGraph`'s labeled multiedges). -/
structure StepLabel (numAction numFair : Nat) where
  act : Fin numAction → Prop
  fair : Fin numFair → Prop

/-- How fairness enabledness is defined for one `WF`/`SF` obligation:
- `graphStep`: `∃ t, admittedOrStutter s t ∧ fairTaken k s t` (`StateAtom::EnabledVia`),
- `rawAction`: `∃ t, fairTaken k s t` (`ENABLED step_k` over unconstrained `t : S`),
- `rawOther act`: `∃ t, act s t` (`ENABLED other_act` for an equivariant action `act`),
- `statePred pred`: direct equivariant state predicate `pred s`. -/
inductive FairEnabledSpec (S : Type) where
  | graphStep
  | rawAction
  | rawOther (act : S → S → Prop)
  | statePred (pred : S → Prop)

/-- Weak (`strong = false`) or strong (`strong = true`) fairness condition on a
trace indexed by `Nat`. -/
def satisfiesFair (strong : Bool) (enabled taken : Nat → Prop) : Prop :=
  if strong then
    (∀ n, ∃ m, n ≤ m ∧ enabled m) → (∀ n, ∃ m, n ≤ m ∧ taken m)
  else
    ∀ n, (∀ m, n ≤ m → enabled m) → ∃ m, n ≤ m ∧ taken m

theorem satisfiesFair_iff_of_equiv {strong : Bool} {en1 en2 tk1 tk2 : Nat → Prop}
    (hen : ∀ m, en1 m ↔ en2 m) (htk : ∀ m, tk1 m ↔ tk2 m) :
    satisfiesFair strong en1 tk1 ↔ satisfiesFair strong en2 tk2 := by
  unfold satisfiesFair
  cases strong
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact forall_congr' fun _ =>
      imp_congr (forall_congr' fun m => imp_congr_right fun _ => hen m)
        (exists_congr fun m => and_congr_right fun _ => htk m)
  · simp only [↓reduceIte]
    exact imp_congr
      (forall_congr' fun _ => exists_congr fun m => and_congr_right fun _ => hen m)
      (forall_congr' fun _ => exists_congr fun m => and_congr_right fun _ => htk m)

/-- Parametric equivariant temporal transition system over an `OrbitQuotient`. -/
structure TemporalSystem {d : Nat} (sizes : Fin d → Nat) (S : Type) where
  oq : OrbitQuotient sizes S
  numStateAtoms : Nat
  numActionAtoms : Nat
  numFair : Nat
  stateAtom : Fin numStateAtoms → S → Prop
  actionAtom : Fin numActionAtoms → S → S → Prop
  fairTaken : Fin numFair → S → S → Prop
  fairStrong : Fin numFair → Bool
  fairEnabledSpec : Fin numFair → FairEnabledSpec S := fun _ => .graphStep
  stateAtom_rename : ∀ p, oq.subgroup.mem p → ∀ i s,
    stateAtom i (oq.rename p s) ↔ stateAtom i s
  actionAtom_rename : ∀ p, oq.subgroup.mem p → ∀ j s t,
    actionAtom j (oq.rename p s) (oq.rename p t) ↔ actionAtom j s t
  fairTaken_rename : ∀ p, oq.subgroup.mem p → ∀ k s t,
    fairTaken k (oq.rename p s) (oq.rename p t) ↔ fairTaken k s t
  fairEnabledSpec_rename : ∀ p, oq.subgroup.mem p → ∀ k,
    match fairEnabledSpec k with
    | .graphStep => True
    | .rawAction => True
    | .rawOther act => ∀ s t, act (oq.rename p s) (oq.rename p t) ↔ act s t
    | .statePred pred => ∀ s, pred (oq.rename p s) ↔ pred s

abbrev QState {d : Nat} {sizes : Fin d → Nat} {S : Type} (oq : OrbitQuotient sizes S) :=
  Quotient oq.setoid

namespace TemporalSystem
variable {d : Nat} {sizes : Fin d → Nat} {S : Type} (ts : TemporalSystem sizes S)

def admittedInit (s : S) : Prop :=
  ts.oq.system.toSystem.initial s ∧ ts.oq.system.constraint s

def admittedStep (s t : S) : Prop :=
  ts.oq.system.toSystem.next s t ∧ ts.oq.system.constraint t ∧ ts.oq.system.actionConstraint s t

def admittedOrStutter (s t : S) : Prop :=
  ts.admittedStep s t ∨ t = s

theorem next_rename_iff {p : GroupPerm sizes} (hp : ts.oq.subgroup.mem p) (s t : S) :
    ts.oq.system.toSystem.next (ts.oq.rename p s) (ts.oq.rename p t) ↔ ts.oq.system.toSystem.next s t := by
  constructor
  · intro h
    have hinv := ts.oq.next_rename p.inverse (ts.oq.subgroup.mem_inverse p hp) _ _ h
    rwa [ts.oq.rename_inverse p s, ts.oq.rename_inverse p t] at hinv
  · exact ts.oq.next_rename p hp s t

theorem admittedStep_rename {p : GroupPerm sizes} (hp : ts.oq.subgroup.mem p) (s t : S) :
    ts.admittedStep (ts.oq.rename p s) (ts.oq.rename p t) ↔ ts.admittedStep s t :=
  and_congr (ts.next_rename_iff hp s t)
    (and_congr (ts.oq.constraint_rename p hp t) (ts.oq.actionConstraint_rename p hp s t))

theorem rename_inj {p : GroupPerm sizes} {s t : S} (h : ts.oq.rename p s = ts.oq.rename p t) :
    s = t := by
  have h1 := congrArg (ts.oq.rename p.inverse) h
  rwa [ts.oq.rename_inverse p s, ts.oq.rename_inverse p t] at h1

theorem admittedOrStutter_rename {p : GroupPerm sizes} (hp : ts.oq.subgroup.mem p) (s t : S) :
    ts.admittedOrStutter (ts.oq.rename p s) (ts.oq.rename p t) ↔ ts.admittedOrStutter s t := by
  apply or_congr (ts.admittedStep_rename hp s t)
  exact ⟨ts.rename_inj, congrArg (ts.oq.rename p)⟩

def fairEnabled (k : Fin ts.numFair) (s : S) : Prop :=
  match ts.fairEnabledSpec k with
  | .graphStep => ∃ t, ts.admittedOrStutter s t ∧ ts.fairTaken k s t
  | .rawAction => ∃ t, ts.fairTaken k s t
  | .rawOther act => ∃ t, act s t
  | .statePred pred => pred s

theorem fairEnabled_rename {p : GroupPerm sizes} (hp : ts.oq.subgroup.mem p)
    (k : Fin ts.numFair) (s : S) :
    ts.fairEnabled k (ts.oq.rename p s) ↔ ts.fairEnabled k s := by
  have hspec := ts.fairEnabledSpec_rename p hp k
  have hinv_mem : ts.oq.subgroup.mem p.inverse := ts.oq.subgroup.mem_inverse p hp
  unfold fairEnabled
  cases hmode : ts.fairEnabledSpec k with
  | graphStep =>
      constructor
      · rintro ⟨t', hstep, htk⟩
        refine ⟨ts.oq.rename p.inverse t', ?_, ?_⟩
        · have hs := (ts.admittedOrStutter_rename hinv_mem (ts.oq.rename p s) t').mpr hstep
          rwa [ts.oq.rename_inverse p s] at hs
        · have ht := (ts.fairTaken_rename p.inverse hinv_mem k (ts.oq.rename p s) t').mpr htk
          rwa [ts.oq.rename_inverse p s] at ht
      · rintro ⟨t, hstep, htk⟩
        exact ⟨ts.oq.rename p t, (ts.admittedOrStutter_rename hp s t).mpr hstep,
          (ts.fairTaken_rename p hp k s t).mpr htk⟩
  | rawAction =>
      constructor
      · rintro ⟨t', htk⟩
        refine ⟨ts.oq.rename p.inverse t', ?_⟩
        have ht := (ts.fairTaken_rename p.inverse hinv_mem k (ts.oq.rename p s) t').mpr htk
        rwa [ts.oq.rename_inverse p s] at ht
      · rintro ⟨t, htk⟩
        exact ⟨ts.oq.rename p t, (ts.fairTaken_rename p hp k s t).mpr htk⟩
  | rawOther act =>
      rw [hmode] at hspec
      have hspec_inv := ts.fairEnabledSpec_rename p.inverse hinv_mem k
      rw [hmode] at hspec_inv
      constructor
      · rintro ⟨t', ha⟩
        refine ⟨ts.oq.rename p.inverse t', ?_⟩
        have ht := (hspec_inv (ts.oq.rename p s) t').mpr ha
        rwa [ts.oq.rename_inverse p s] at ht
      · rintro ⟨t, ha⟩
        exact ⟨ts.oq.rename p t, (hspec s t).mpr ha⟩
  | statePred pred =>
      rw [hmode] at hspec
      exact hspec s

def quotientInit (q : QState ts.oq) : Prop :=
  ts.oq.constrainedReduced.initial q ∧ ts.oq.constrainedReduced.constraint q

def quotientStateAtom (i : Fin ts.numStateAtoms) (q : QState ts.oq) : Prop :=
  Quotient.liftOn q (ts.stateAtom i) (by
    rintro a b ⟨p, hp, rfl⟩
    exact propext (ts.stateAtom_rename p hp i a).symm)

def quotientFairEnabled (k : Fin ts.numFair) (q : QState ts.oq) : Prop :=
  Quotient.liftOn q (ts.fairEnabled k) (by
    rintro a b ⟨p, hp, rfl⟩
    exact propext (ts.fairEnabled_rename hp k a).symm)

theorem quotientStateAtom_mk (i : Fin ts.numStateAtoms) (s : S) :
    ts.quotientStateAtom i (ts.oq.symProject s) ↔ ts.stateAtom i s :=
  Iff.rfl

theorem quotientFairEnabled_mk (k : Fin ts.numFair) (s : S) :
    ts.quotientFairEnabled k (ts.oq.symProject s) ↔ ts.fairEnabled k s :=
  Iff.rfl

def stepMatchesLabel (s t : S) (l : StepLabel ts.numActionAtoms ts.numFair) : Prop :=
  (∀ j, ts.actionAtom j s t ↔ l.act j) ∧ (∀ k, ts.fairTaken k s t ↔ l.fair k)

def concreteLabel (s t : S) : StepLabel ts.numActionAtoms ts.numFair where
  act j := ts.actionAtom j s t
  fair k := ts.fairTaken k s t

theorem stepMatchesLabel_concrete (s t : S) : ts.stepMatchesLabel s t (ts.concreteLabel s t) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

def quotientStep (q : QState ts.oq) (l : StepLabel ts.numActionAtoms ts.numFair) (r : QState ts.oq) : Prop :=
  ∃ a b : S, ts.oq.symProject a = q ∧ ts.admittedOrStutter a b ∧ ts.oq.symProject b = r ∧ ts.stepMatchesLabel a b l

theorem quotientInit_iff (q : QState ts.oq) :
    ts.quotientInit q ↔ ∃ s : S, ts.admittedInit s ∧ ts.oq.symProject s = q := by
  have hc := ts.oq.symmetry_constrained_certificate
  constructor
  · rintro ⟨hi, hcons⟩
    obtain ⟨s, hs, rfl⟩ := (hc.initial q).mp hi
    exact ⟨s, ⟨hs, (hc.constraint s).mpr hcons⟩, rfl⟩
  · rintro ⟨s, ⟨hs, hcons⟩, rfl⟩
    exact ⟨(hc.initial _).mpr ⟨s, hs, rfl⟩, (hc.constraint s).mp hcons⟩

theorem quotientStep_lift {s : S} {l : StepLabel ts.numActionAtoms ts.numFair} {r : QState ts.oq}
    (hstep : ts.quotientStep (ts.oq.symProject s) l r) :
    ∃ t : S, ts.admittedOrStutter s t ∧ ts.oq.symProject t = r ∧ ts.stepMatchesLabel s t l := by
  rcases hstep with ⟨a, b, ha, hab, hb, hact, hfair⟩
  obtain ⟨p, hp, hpa⟩ := Quotient.exact ha
  refine ⟨ts.oq.rename p b, ?_, (ts.oq.symProject_rename hp b).trans hb, ?_, ?_⟩
  · have h := (ts.admittedOrStutter_rename hp a b).mpr hab
    rwa [hpa] at h
  · intro j
    have h := ts.actionAtom_rename p hp j a b
    rw [hpa] at h
    exact h.trans (hact j)
  · intro k
    have h := ts.fairTaken_rename p hp k a b
    rw [hpa] at h
    exact h.trans (hfair k)

theorem graphFairEnabled_iff_quotientStep (k : Fin ts.numFair)
    (hmode : ts.fairEnabledSpec k = .graphStep) (s : S) :
    ts.fairEnabled k s ↔ ∃ l r, ts.quotientStep (ts.oq.symProject s) l r ∧ l.fair k := by
  unfold fairEnabled
  rw [hmode]
  constructor
  · rintro ⟨t, hstep, htk⟩
    exact ⟨ts.concreteLabel s t, ts.oq.symProject t,
      ⟨s, t, rfl, hstep, rfl, ts.stepMatchesLabel_concrete s t⟩, htk⟩
  · rintro ⟨l, r, hq, hlf⟩
    obtain ⟨t, hstep, _, _, hfair⟩ := ts.quotientStep_lift hq
    exact ⟨t, hstep, (hfair k).mpr hlf⟩

def ConcreteAdmittedTrace (σ : Nat → S) : Prop :=
  ts.admittedInit (σ 0) ∧ ∀ n, ts.admittedOrStutter (σ n) (σ (n + 1))

def ConcreteFairTrace (σ : Nat → S) : Prop :=
  ts.ConcreteAdmittedTrace σ ∧
    ∀ k : Fin ts.numFair,
      satisfiesFair (ts.fairStrong k) (fun n => ts.fairEnabled k (σ n)) (fun n => ts.fairTaken k (σ n) (σ (n + 1)))

def QuotientAdmittedTrace (τ : Nat → QState ts.oq) (lbl : Nat → StepLabel ts.numActionAtoms ts.numFair) : Prop :=
  ts.quotientInit (τ 0) ∧ ∀ n, ts.quotientStep (τ n) (lbl n) (τ (n + 1))

def QuotientFairTrace (τ : Nat → QState ts.oq) (lbl : Nat → StepLabel ts.numActionAtoms ts.numFair) : Prop :=
  ts.QuotientAdmittedTrace τ lbl ∧
    ∀ k : Fin ts.numFair,
      satisfiesFair (ts.fairStrong k) (fun n => ts.quotientFairEnabled k (τ n)) (fun n => (lbl n).fair k)

def evalConcreteLtl (φ : LtlFormula ts.numStateAtoms ts.numActionAtoms) (σ : Nat → S) (n : Nat) : Prop :=
  evalLtlAt (fun i k => ts.stateAtom i (σ k)) (fun j k => ts.actionAtom j (σ k) (σ (k + 1))) φ n

def evalQuotientLtl (φ : LtlFormula ts.numStateAtoms ts.numActionAtoms)
    (τ : Nat → QState ts.oq) (lbl : Nat → StepLabel ts.numActionAtoms ts.numFair) (n : Nat) : Prop :=
  evalLtlAt (fun i k => ts.quotientStateAtom i (τ k)) (fun j k => (lbl k).act j) φ n

theorem trace_projects (σ : Nat → S) (hσ : ts.ConcreteFairTrace σ) :
    let τ : Nat → QState ts.oq := fun n => ts.oq.symProject (σ n)
    let lbl : Nat → StepLabel ts.numActionAtoms ts.numFair := fun n => ts.concreteLabel (σ n) (σ (n + 1))
    ts.QuotientFairTrace τ lbl ∧
      ∀ φ n, ts.evalConcreteLtl φ σ n ↔ ts.evalQuotientLtl φ τ lbl n := by
  rcases hσ with ⟨⟨hinit, hstep⟩, hfair⟩
  refine ⟨⟨⟨(ts.quotientInit_iff _).mpr ⟨σ 0, hinit, rfl⟩, fun n =>
    ⟨σ n, σ (n + 1), rfl, hstep n, rfl, ts.stepMatchesLabel_concrete (σ n) (σ (n + 1))⟩⟩,
    fun k => (satisfiesFair_iff_of_equiv (fun _ => Iff.rfl) (fun _ => Iff.rfl)).mp (hfair k)⟩, ?_⟩
  intro φ n
  exact evalLtlAt_iff_of_equiv (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) φ n

private def liftStepSeq (τ : Nat → QState ts.oq) (lbl : Nat → StepLabel ts.numActionAtoms ts.numFair)
    (hadm : ts.QuotientAdmittedTrace τ lbl) :
    (n : Nat) → { s : S // ts.oq.symProject s = τ n }
  | 0 =>
      let hex := (ts.quotientInit_iff (τ 0)).mp hadm.1
      ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
  | n + 1 =>
      let prev := liftStepSeq τ lbl hadm n
      let hstep : ts.quotientStep (ts.oq.symProject prev.val) (lbl n) (τ (n + 1)) := by
        rw [prev.property]
        exact hadm.2 n
      let hex := ts.quotientStep_lift hstep
      ⟨Classical.choose hex, (Classical.choose_spec hex).2.1⟩

private theorem liftStepSeq_init (τ : Nat → QState ts.oq) (lbl : Nat → StepLabel ts.numActionAtoms ts.numFair)
    (hadm : ts.QuotientAdmittedTrace τ lbl) :
    ts.admittedInit (ts.liftStepSeq τ lbl hadm 0).val := by
  simp only [liftStepSeq]
  exact (Classical.choose_spec ((ts.quotientInit_iff (τ 0)).mp hadm.1)).1

private theorem liftStepSeq_step (τ : Nat → QState ts.oq) (lbl : Nat → StepLabel ts.numActionAtoms ts.numFair)
    (hadm : ts.QuotientAdmittedTrace τ lbl) (n : Nat) :
    ts.admittedOrStutter (ts.liftStepSeq τ lbl hadm n).val (ts.liftStepSeq τ lbl hadm (n + 1)).val ∧
      ts.stepMatchesLabel (ts.liftStepSeq τ lbl hadm n).val (ts.liftStepSeq τ lbl hadm (n + 1)).val (lbl n) := by
  simp only [liftStepSeq]
  have hstep : ts.quotientStep (ts.oq.symProject (ts.liftStepSeq τ lbl hadm n).val) (lbl n) (τ (n + 1)) := by
    rw [(ts.liftStepSeq τ lbl hadm n).property]
    exact hadm.2 n
  have hspec := Classical.choose_spec (ts.quotientStep_lift hstep)
  exact ⟨hspec.1, hspec.2.2⟩

theorem quotient_admitted_trace_lifts (τ : Nat → QState ts.oq)
    (lbl : Nat → StepLabel ts.numActionAtoms ts.numFair)
    (hadm : ts.QuotientAdmittedTrace τ lbl) :
    ∃ σ : Nat → S,
      ts.ConcreteAdmittedTrace σ ∧
      (∀ n, ts.oq.symProject (σ n) = τ n) ∧
      (∀ n, ts.stepMatchesLabel (σ n) (σ (n + 1)) (lbl n)) := by
  let σ : Nat → S := fun n => (ts.liftStepSeq τ lbl hadm n).val
  refine ⟨σ, ⟨ts.liftStepSeq_init τ lbl hadm, fun n => (ts.liftStepSeq_step τ lbl hadm n).1⟩,
    fun n => (ts.liftStepSeq τ lbl hadm n).property,
    fun n => (ts.liftStepSeq_step τ lbl hadm n).2⟩

theorem quotient_trace_lifts (τ : Nat → QState ts.oq)
    (lbl : Nat → StepLabel ts.numActionAtoms ts.numFair)
    (hτ : ts.QuotientFairTrace τ lbl) :
    ∃ σ : Nat → S,
      ts.ConcreteFairTrace σ ∧
      (∀ n, ts.oq.symProject (σ n) = τ n) ∧
      (∀ n, ts.stepMatchesLabel (σ n) (σ (n + 1)) (lbl n)) ∧
      (∀ φ n, ts.evalConcreteLtl φ σ n ↔ ts.evalQuotientLtl φ τ lbl n) := by
  obtain ⟨σ, hadm, hproj, hlbl⟩ := ts.quotient_admitted_trace_lifts τ lbl hτ.1
  have hst : ∀ i k, ts.stateAtom i (σ k) ↔ ts.quotientStateAtom i (τ k) := fun i k => by
    rw [← hproj k]; exact Iff.rfl
  have hen : ∀ f k, ts.fairEnabled f (σ k) ↔ ts.quotientFairEnabled f (τ k) := fun f k => by
    rw [← hproj k]; exact Iff.rfl
  refine ⟨σ, ⟨hadm, fun k =>
    (satisfiesFair_iff_of_equiv (hen k) (fun n => (hlbl n).2 k)).mpr (hτ.2 k)⟩,
    hproj, hlbl, fun φ n => evalLtlAt_iff_of_equiv hst (fun j k => (hlbl k).1 j) φ n⟩

theorem temporal_optimization_correct (φ : LtlFormula ts.numStateAtoms ts.numActionAtoms) :
    (∀ σ, ts.ConcreteFairTrace σ → ts.evalConcreteLtl φ σ 0) ↔
    (∀ τ lbl, ts.QuotientFairTrace τ lbl → ts.evalQuotientLtl φ τ lbl 0) := by
  constructor
  · intro hconc τ lbl hτ
    obtain ⟨σ, hσ, _, _, heval⟩ := ts.quotient_trace_lifts τ lbl hτ
    exact (heval φ 0).mp (hconc σ hσ)
  · intro hquot σ hσ
    obtain ⟨hτ, heval⟩ := ts.trace_projects σ hσ
    exact (heval φ 0).mpr (hquot _ _ hτ)

end TemporalSystem

/-! ### Core Lean 4 Pigeonhole Principle and Finite-Orbit Lasso Lifting -/

theorem list_pigeonhole {α : Type} :
    ∀ (L : List α) (f : Nat → α),
      (∀ i, i ≤ L.length → f i ∈ L) →
      ∃ i j, i < j ∧ j ≤ L.length ∧ f i = f j
  | [], f, hf => absurd (hf 0 (Nat.le_refl 0)) (List.not_mem_nil)
  | a :: rest, f, hf => by
      by_cases hdup : ∃ i j, i < j ∧ j ≤ rest.length + 1 ∧ f i = a ∧ f j = a
      · rcases hdup with ⟨i, j, hlt, hle, hi, hj⟩
        exact ⟨i, j, hlt, hle, hi.trans hj.symm⟩
      · by_cases hex : ∃ k, k ≤ rest.length ∧ f k = a
        · rcases hex with ⟨k, hk_le, hk_eq⟩
          let g : Nat → α := fun m => if m < k then f m else f (m + 1)
          have hg : ∀ m, m ≤ rest.length → g m ∈ rest := by
            intro m hm
            dsimp only [g]
            split
            · rename_i hlt
              have hmem := hf m (by simp only [List.length_cons]; omega)
              rcases List.mem_cons.mp hmem with heq | hrest
              · exact absurd ⟨m, k, hlt, by omega, heq, hk_eq⟩ hdup
              · exact hrest
            · rename_i hge
              have hmem := hf (m + 1) (by simp only [List.length_cons]; omega)
              rcases List.mem_cons.mp hmem with heq | hrest
              · exact absurd ⟨k, m + 1, by omega, by omega, hk_eq, heq⟩ hdup
              · exact hrest
          obtain ⟨i, j, hlt, hle, heq⟩ := list_pigeonhole rest g hg
          let i' := if i < k then i else i + 1
          let j' := if j < k then j else j + 1
          refine ⟨i', j', ?_, ?_, ?_⟩
          · dsimp only [i', j']; split <;> split <;> omega
          · dsimp only [j']; simp only [List.length_cons]; split <;> omega
          · by_cases hi : i < k <;> by_cases hj : j < k <;>
              simp only [g, i', j', hi, hj, ↓reduceIte] at heq ⊢ <;> exact heq
        · have hf_rest : ∀ m, m ≤ rest.length → f m ∈ rest := by
            intro m hm
            have hmem := hf m (by simp only [List.length_cons]; omega)
            rcases List.mem_cons.mp hmem with heq | hrest
            · exact absurd ⟨m, hm, heq⟩ hex
            · exact hrest
          obtain ⟨i, j, hlt, hle, heq⟩ := list_pigeonhole rest f hf_rest
          exact ⟨i, j, hlt, by simp only [List.length_cons]; omega, heq⟩

private def allFinFuns : (n m : Nat) → List (Fin n → Fin m)
  | 0, _ => [fun i => nomatch i]
  | n + 1, m =>
      (List.finRange m).flatMap fun v =>
        (allFinFuns n m).map fun f =>
          fun i => if h : i.val < n then f ⟨i.val, h⟩ else v

private theorem mem_allFinFuns : ∀ (n m : Nat) (f : Fin n → Fin m), f ∈ allFinFuns n m
  | 0, _, f => by
      simp only [allFinFuns, List.mem_singleton]
      funext i; exact nomatch i
  | n + 1, m, f => by
      simp only [allFinFuns, List.mem_flatMap, List.mem_map]
      refine ⟨f ⟨n, Nat.lt_succ_self n⟩, List.mem_finRange _,
        fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, mem_allFinFuns n m _, ?_⟩
      funext i
      by_cases h : i.val < n
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte]
        have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by have := i.isLt; omega)
        rw [hi]

private def allPerms (m : Nat) : List (Permutation (Fin m)) :=
  letI := Classical.propDecidable
  (allFinFuns m m).filterMap fun f =>
    if h : ∃ p : Permutation (Fin m), p.toFun = f then some (Classical.choose h) else none

private theorem mem_allPerms (m : Nat) (p : Permutation (Fin m)) : p ∈ allPerms m := by
  letI := Classical.propDecidable
  simp only [allPerms, List.mem_filterMap]
  refine ⟨p.toFun, mem_allFinFuns m m p.toFun, ?_⟩
  have hex : ∃ q : Permutation (Fin m), q.toFun = p.toFun := ⟨p, rfl⟩
  simp only [hex, ↓reduceDIte, Option.some.injEq]
  exact Permutation.ext (Classical.choose_spec hex)

private def allGroupPerms : ∀ {d : Nat} (sizes : Fin d → Nat), List (GroupPerm sizes)
  | 0, _ => [fun g => nomatch g]
  | d + 1, sizes =>
      let sizesInit : Fin d → Nat := fun g => sizes ⟨g.val, Nat.lt_succ_of_lt g.isLt⟩
      (allPerms (sizes ⟨d, Nat.lt_succ_self d⟩)).flatMap fun pLast =>
        (allGroupPerms sizesInit).map fun pInit =>
          fun g =>
            if h : g.val < d then pInit ⟨g.val, h⟩
            else (by
              have hg : g = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (show g.val = d by have := g.isLt; omega)
              rw [hg]
              exact pLast)

private theorem mem_allGroupPerms :
    ∀ {d : Nat} (sizes : Fin d → Nat) (p : GroupPerm sizes), p ∈ allGroupPerms sizes
  | 0, _, p => by
      simp only [allGroupPerms, List.mem_singleton]
      funext g; exact nomatch g
  | d + 1, sizes, p => by
      simp only [allGroupPerms, List.mem_flatMap, List.mem_map]
      refine ⟨p ⟨d, Nat.lt_succ_self d⟩, mem_allPerms _ _,
        fun g => p ⟨g.val, Nat.lt_succ_of_lt g.isLt⟩, mem_allGroupPerms _ _, ?_⟩
      funext g
      by_cases h : g.val < d
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte]
        have hg : g = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (show g.val = d by have := g.isLt; omega)
        subst hg
        rfl

/-- Every orbit of an `OrbitQuotient sizes S` has a finite covering list. -/
theorem TemporalSystem.orbit_finite {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (ts : TemporalSystem sizes S) (q : QState ts.oq) :
    ∃ orbit_cover : List S, ∀ s', ts.oq.symProject s' = q → s' ∈ orbit_cover := by
  obtain ⟨c₀, rfl⟩ := Quotient.exists_rep q
  refine ⟨(allGroupPerms sizes).map (fun p => ts.oq.rename p c₀), ?_⟩
  intro s' hs'
  obtain ⟨p, _, hp⟩ := Quotient.exact hs'.symm
  exact List.mem_map.mpr ⟨p, mem_allGroupPerms sizes p, hp⟩

/-- Finite representation of a periodic quotient lasso `(pref, cyc)` with `cyc ≠ []`. -/
structure QuotientLasso {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (ts : TemporalSystem sizes S) where
  pref : List (QState ts.oq × StepLabel ts.numActionAtoms ts.numFair)
  cyc : List (QState ts.oq × StepLabel ts.numActionAtoms ts.numFair)
  cyc_nonempty : cyc ≠ []

namespace QuotientLasso
variable {d : Nat} {sizes : Fin d → Nat} {S : Type} {ts : TemporalSystem sizes S}

theorem cycLen_pos (lasso : QuotientLasso ts) : 0 < lasso.cyc.length :=
  List.length_pos_iff.mpr lasso.cyc_nonempty

def cycleEntry (lasso : QuotientLasso ts) : QState ts.oq :=
  (lasso.cyc[0]'(lasso.cycLen_pos)).1

def entryAt (lasso : QuotientLasso ts) (n : Nat) :
    QState ts.oq × StepLabel ts.numActionAtoms ts.numFair :=
  if h : n < lasso.pref.length then
    lasso.pref[n]'h
  else
    lasso.cyc[(n - lasso.pref.length) % lasso.cyc.length]'(Nat.mod_lt _ lasso.cycLen_pos)

def trace (lasso : QuotientLasso ts) (n : Nat) : QState ts.oq :=
  (lasso.entryAt n).1

def labels (lasso : QuotientLasso ts) (n : Nat) : StepLabel ts.numActionAtoms ts.numFair :=
  (lasso.entryAt n).2

/-- Finite step-by-step validity of a quotient lasso. -/
def Valid (lasso : QuotientLasso ts) : Prop :=
  ts.quotientInit (lasso.trace 0) ∧
  (∀ (k : Nat) (hk : k < lasso.pref.length),
    ts.quotientStep (lasso.pref[k]'hk).1 (lasso.pref[k]'hk).2 (lasso.trace (k + 1))) ∧
  (∀ (r : Nat) (hr : r < lasso.cyc.length),
    ts.quotientStep (lasso.cyc[r]'hr).1 (lasso.cyc[r]'hr).2
      (lasso.cyc[(r + 1) % lasso.cyc.length]'(Nat.mod_lt _ lasso.cycLen_pos)).1)

theorem Valid.toAdmittedTrace {lasso : QuotientLasso ts} (hv : lasso.Valid) :
    ts.QuotientAdmittedTrace lasso.trace lasso.labels := by
  rcases hv with ⟨hinit, hpref, hcyc⟩
  refine ⟨hinit, fun n => ?_⟩
  by_cases hn : n < lasso.pref.length
  · simpa only [trace, labels, entryAt, hn, ↓reduceDIte] using hpref n hn
  · have hge : lasso.pref.length ≤ n := Nat.le_of_not_lt hn
    have hn1 : ¬ (n + 1 < lasso.pref.length) := by omega
    have hpos := lasso.cycLen_pos
    let r := (n - lasso.pref.length) % lasso.cyc.length
    have hr : r < lasso.cyc.length := Nat.mod_lt _ hpos
    have hmod : (n + 1 - lasso.pref.length) % lasso.cyc.length = (r + 1) % lasso.cyc.length := by
      have hsub : n + 1 - lasso.pref.length = (n - lasso.pref.length) + 1 := by omega
      rw [hsub, Nat.add_mod]
      simp only [r, Nat.add_mod, Nat.mod_mod]
    have hnext : lasso.trace (n + 1) = (lasso.cyc[(r + 1) % lasso.cyc.length]'(Nat.mod_lt _ hpos)).1 := by
      simp only [trace, entryAt, hn1, ↓reduceDIte, hmod]
    rw [hnext]
    simpa only [trace, labels, entryAt, hn, ↓reduceDIte, r] using hcyc r hr

theorem trace_cycle_mul (lasso : QuotientLasso ts) (m : Nat) :
    lasso.trace (lasso.pref.length + m * lasso.cyc.length) = lasso.cycleEntry := by
  have hge : ¬ (lasso.pref.length + m * lasso.cyc.length < lasso.pref.length) := by omega
  have hsub : lasso.pref.length + m * lasso.cyc.length - lasso.pref.length = m * lasso.cyc.length := by omega
  simp only [trace, entryAt, hge, ↓reduceDIte, hsub, Nat.mul_mod_left, cycleEntry]

theorem entryAt_shift (lasso : QuotientLasso ts) (k n : Nat) (hn : lasso.pref.length ≤ n) :
    lasso.entryAt (n + k * lasso.cyc.length) = lasso.entryAt n := by
  have hn1 : ¬ (n < lasso.pref.length) := by omega
  have hn2 : ¬ (n + k * lasso.cyc.length < lasso.pref.length) := by omega
  have hsub : n + k * lasso.cyc.length - lasso.pref.length = (n - lasso.pref.length) + k * lasso.cyc.length := by omega
  simp only [entryAt, hn1, hn2, ↓reduceDIte, hsub, Nat.add_mul_mod_self_right]

end QuotientLasso

/-- A concrete periodic lasso in `S` with prefix length `prefixLen` and positive
cycle length `cycleLen`. -/
structure ConcreteLasso (S : Type) where
  trace : Nat → S
  prefixLen : Nat
  cycleLen : Nat
  cycleLen_pos : 0 < cycleLen
  periodic : ∀ n, prefixLen ≤ n → trace (n + cycleLen) = trace n

private def foldPeriodic {S : Type} (σ : Nat → S) (P L : Nat) : Nat → S :=
  fun n => if n < P then σ n else σ (P + (n - P) % L)

private theorem foldPeriodic_lt {S : Type} (σ : Nat → S) {P L n : Nat} (h : n < P) :
    foldPeriodic σ P L n = σ n := by
  simp only [foldPeriodic, h, ↓reduceIte]

private theorem foldPeriodic_ge {S : Type} (σ : Nat → S) {P L n : Nat} (h : P ≤ n) :
    foldPeriodic σ P L n = σ (P + (n - P) % L) := by
  have hnot : ¬ (n < P) := by omega
  simp only [foldPeriodic, hnot, ↓reduceIte]

private theorem foldPeriodic_periodic {S : Type} (σ : Nat → S) (P L : Nat) (n : Nat) (h : P ≤ n) :
    foldPeriodic σ P L (n + L) = foldPeriodic σ P L n := by
  rw [foldPeriodic_ge σ (by omega), foldPeriodic_ge σ h]
  have hsub : n + L - P = (n - P) + L := by omega
  rw [hsub, Nat.add_mod_right]

/-- Unrolling a fair quotient lasso `(pref, cyc)` at most `orbit_cover.length`
times produces two concrete cycle-entry indices `i < j ≤ orbit_cover.length`
with identical concrete states `σ (pref.length + i * cyc.length) = σ (pref.length + j * cyc.length)`,
closing a genuine concrete fair lasso in `S` with identical LTL truth values. -/
theorem TemporalSystem.quotient_lasso_lifts {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (ts : TemporalSystem sizes S)
    (lasso : QuotientLasso ts)
    (hfair : ts.QuotientFairTrace lasso.trace lasso.labels)
    (orbit_cover : List S)
    (hcover : ∀ s', ts.oq.symProject s' = lasso.cycleEntry → s' ∈ orbit_cover) :
    ∃ (cl : ConcreteLasso S) (i j : Nat),
      i < j ∧
      j ≤ orbit_cover.length ∧
      cl.prefixLen = lasso.pref.length + i * lasso.cyc.length ∧
      cl.cycleLen = (j - i) * lasso.cyc.length ∧
      ts.ConcreteFairTrace cl.trace ∧
      (∀ n, ts.oq.symProject (cl.trace n) = lasso.trace n) ∧
      (∀ φ, ts.evalConcreteLtl φ cl.trace 0 ↔ ts.evalQuotientLtl φ lasso.trace lasso.labels 0) := by
  obtain ⟨σ, hσ_fair, hσ_proj, hσ_lbl, _⟩ := ts.quotient_trace_lifts lasso.trace lasso.labels hfair
  let c : Nat → S := fun m => σ (lasso.pref.length + m * lasso.cyc.length)
  have hc_mem : ∀ m, m ≤ orbit_cover.length → c m ∈ orbit_cover := fun m _ =>
    hcover (c m) ((hσ_proj _).trans (lasso.trace_cycle_mul m))
  obtain ⟨i, j, hij, hj_le, hcij⟩ := list_pigeonhole orbit_cover c hc_mem
  let P := lasso.pref.length + i * lasso.cyc.length
  let k := j - i
  have hk_pos : 0 < k := by omega
  have hL_pos : 0 < k * lasso.cyc.length := Nat.mul_pos hk_pos lasso.cycLen_pos
  let L := k * lasso.cyc.length
  have hPL : P + L = lasso.pref.length + j * lasso.cyc.length := by
    dsimp only [P, L, k]
    have hmul : i * lasso.cyc.length + (j - i) * lasso.cyc.length = j * lasso.cyc.length := by
      rw [← Nat.add_mul]
      have : i + (j - i) = j := by omega
      rw [this]
    omega
  have hclose : σ (P + L) = σ P := by
    rw [hPL]
    exact hcij.symm
  let τc : Nat → S := foldPeriodic σ P L
  let cl : ConcreteLasso S := {
    trace := τc
    prefixLen := P
    cycleLen := L
    cycleLen_pos := hL_pos
    periodic := foldPeriodic_periodic σ P L
  }
  have hinit : ts.admittedInit (τc 0) := by
    dsimp only [τc]
    by_cases hP0 : 0 < P
    · rw [foldPeriodic_lt σ hP0]; exact hσ_fair.1.1
    · have hP : P = 0 := by omega
      rw [foldPeriodic_ge σ (by omega)]
      simp only [hP, Nat.zero_sub, Nat.zero_mod, Nat.add_zero]
      exact hσ_fair.1.1
  have hstep_and_lbl : ∀ n,
      ts.admittedOrStutter (τc n) (τc (n + 1)) ∧ ts.stepMatchesLabel (τc n) (τc (n + 1)) (lasso.labels n) := by
    intro n
    dsimp only [τc]
    by_cases h1 : n + 1 < P
    · rw [foldPeriodic_lt σ (by omega), foldPeriodic_lt σ h1]
      exact ⟨hσ_fair.1.2 n, hσ_lbl n⟩
    · by_cases h2 : n < P
      · have hEq : n + 1 = P := by omega
        rw [foldPeriodic_lt σ h2, foldPeriodic_ge σ (by omega)]
        simp only [hEq, Nat.sub_self, Nat.zero_mod, Nat.add_zero]
        rw [← hEq]
        exact ⟨hσ_fair.1.2 n, hσ_lbl n⟩
      · have hge : P ≤ n := Nat.le_of_not_lt h2
        let r := (n - P) % L
        have hr : r < L := Nat.mod_lt _ hL_pos
        have hq : n - P = L * ((n - P) / L) + r := (Nat.div_add_mod (n - P) L).symm
        have hlbl_eq : lasso.labels (P + r) = lasso.labels n := by
          have hn_eq : n = (P + r) + ((n - P) / L * k) * lasso.cyc.length := by
            have : L * ((n - P) / L) = ((n - P) / L * k) * lasso.cyc.length := by
              dsimp only [L]
              rw [Nat.mul_comm (k * lasso.cyc.length), Nat.mul_assoc]
            omega
          have hge_pr : lasso.pref.length ≤ P + r := by dsimp only [P]; omega
          have hent := lasso.entryAt_shift ((n - P) / L * k) (P + r) hge_pr
          rw [← hn_eq] at hent
          exact (congrArg Prod.snd hent).symm
        rw [foldPeriodic_ge σ hge, foldPeriodic_ge σ (by omega)]
        by_cases hlast : r + 1 < L
        · have hmod1 : (n + 1 - P) % L = r + 1 := by
            have hsub : n + 1 - P = L * ((n - P) / L) + (r + 1) := by omega
            rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
          rw [hmod1, ← Nat.add_assoc, ← hlbl_eq]
          exact ⟨hσ_fair.1.2 (P + r), hσ_lbl (P + r)⟩
        · have hr_eq : r + 1 = L := by omega
          have hmod0 : (n + 1 - P) % L = 0 := by
            have hsub : n + 1 - P = L * ((n - P) / L + 1) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            rw [hsub, Nat.mul_mod_right]
          rw [hmod0, Nat.add_zero, ← hclose]
          have hpr1 : P + L = (P + r) + 1 := by omega
          rw [hpr1, ← hlbl_eq]
          exact ⟨hσ_fair.1.2 (P + r), hσ_lbl (P + r)⟩
  have hproj : ∀ n, ts.oq.symProject (τc n) = lasso.trace n := by
    intro n
    dsimp only [τc]
    by_cases hn : n < P
    · rw [foldPeriodic_lt σ hn]
      exact hσ_proj n
    · have hge : P ≤ n := Nat.le_of_not_lt hn
      let r := (n - P) % L
      have hq : n - P = L * ((n - P) / L) + r := (Nat.div_add_mod (n - P) L).symm
      have hn_eq : n = (P + r) + ((n - P) / L * k) * lasso.cyc.length := by
        have : L * ((n - P) / L) = ((n - P) / L * k) * lasso.cyc.length := by
          dsimp only [L]
          rw [Nat.mul_comm (k * lasso.cyc.length), Nat.mul_assoc]
        omega
      have hge_pr : lasso.pref.length ≤ P + r := by dsimp only [P]; omega
      have hent := lasso.entryAt_shift ((n - P) / L * k) (P + r) hge_pr
      rw [← hn_eq] at hent
      rw [foldPeriodic_ge σ hge]
      exact (hσ_proj (P + r)).trans (congrArg Prod.fst hent).symm
  have hst_iff : ∀ a m, ts.stateAtom a (τc m) ↔ ts.quotientStateAtom a (lasso.trace m) := fun a m => by
    rw [← hproj m]; exact Iff.rfl
  have hen_iff : ∀ f m, ts.fairEnabled f (τc m) ↔ ts.quotientFairEnabled f (lasso.trace m) := fun f m => by
    rw [← hproj m]; exact Iff.rfl
  have hcfair : ts.ConcreteFairTrace τc :=
    ⟨⟨hinit, fun n => (hstep_and_lbl n).1⟩, fun f =>
      (satisfiesFair_iff_of_equiv (hen_iff f) (fun n => (hstep_and_lbl n).2.2 f)).mpr (hfair.2 f)⟩
  refine ⟨cl, i, j, hij, hj_le, rfl, rfl, hcfair, hproj, fun φ =>
    evalLtlAt_iff_of_equiv hst_iff (fun a n => (hstep_and_lbl n).2.1 a) φ 0⟩

/-! ### Form-Backed Bridge for `EquivRule` and `SubgroupSymRule` -/

/-- Lowered temporal state atom: either an ordinary state formula or a top-level
`ENABLED(actionForm)` formula (`∃ t, evalForm ops (lift s) (lift t) emptyEnv actionForm`). -/
inductive StateAtomForm (d : Nat) (W : Type) where
  | pred (form : Form d W)
  | enabled (actionForm : Form d W)

/-- Lowered fairness enabledness specification. -/
inductive FairEnabledForm (d : Nat) (W : Type) where
  | graphStep
  | rawAction
  | rawOther (actionForm : Form d W)
  | statePred (form : Form d W)

/-- One lowered weak/strong fairness obligation. -/
structure FairObligation (d : Nat) (W : Type) where
  strong : Bool
  stepForm : Form d W
  enabledForm : FairEnabledForm d W := .graphStep

/-- Unified form-backed temporal model over any `OrbitQuotient` whose states
lift equivariantly into `EquivRule.State W sizes A` (covering both full product
groups via `lift := id` and constant-stabilizing subgroups via `liftState`). -/
structure FormModel {d : Nat} (sizes : Fin d → Nat) (S W A : Type) [HasNatAtom A] where
  oq : OrbitQuotient sizes S
  ops : AtomOps A
  lift : S → State W sizes A
  lift_rename : ∀ p, oq.subgroup.mem p → ∀ s, lift (oq.rename p s) = renameState p (lift s)
  stateAtoms : List (StateAtomForm d W)
  actionAtoms : List (Form d W)
  fairness : List (FairObligation d W)

namespace FormModel
variable {d : Nat} {sizes : Fin d → Nat} {S W A : Type} [HasNatAtom A]
  (m : FormModel sizes S W A)

private theorem evalForm_lift_rename {p : GroupPerm sizes} (hp : m.oq.subgroup.mem p)
    (s t : S) (f : Form d W) :
    evalForm m.ops (m.lift (m.oq.rename p s)) (m.lift (m.oq.rename p t)) emptyEnv f ↔
      evalForm m.ops (m.lift s) (m.lift t) emptyEnv f := by
  rw [m.lift_rename p hp s, m.lift_rename p hp t]
  have h := evalForm_equivariant p m.ops (m.lift s) (m.lift t) emptyEnv f
  rwa [renameEnv_empty] at h

def evalStateAtomForm (s : S) : StateAtomForm d W → Prop
  | .pred f => evalForm m.ops (m.lift s) (m.lift s) emptyEnv f
  | .enabled a => ∃ t : S, evalForm m.ops (m.lift s) (m.lift t) emptyEnv a

theorem evalStateAtomForm_rename {p : GroupPerm sizes} (hp : m.oq.subgroup.mem p)
    (s : S) (sa : StateAtomForm d W) :
    m.evalStateAtomForm (m.oq.rename p s) sa ↔ m.evalStateAtomForm s sa := by
  cases sa with
  | pred f => exact m.evalForm_lift_rename hp s s f
  | enabled a =>
      have hinv := m.oq.subgroup.mem_inverse p hp
      constructor
      · rintro ⟨t', ht'⟩
        refine ⟨m.oq.rename p.inverse t', ?_⟩
        have h := (m.evalForm_lift_rename hinv (m.oq.rename p s) t' a).mpr ht'
        rwa [m.oq.rename_inverse p s] at h
      · rintro ⟨t, ht⟩
        exact ⟨m.oq.rename p t, (m.evalForm_lift_rename hp s t a).mpr ht⟩

def evalFairEnabledForm : FairEnabledForm d W → FairEnabledSpec S
  | .graphStep => .graphStep
  | .rawAction => .rawAction
  | .rawOther a => .rawOther (fun s t => evalForm m.ops (m.lift s) (m.lift t) emptyEnv a)
  | .statePred f => .statePred (fun s => evalForm m.ops (m.lift s) (m.lift s) emptyEnv f)

def toTemporalSystem : TemporalSystem sizes S where
  oq := m.oq
  numStateAtoms := m.stateAtoms.length
  numActionAtoms := m.actionAtoms.length
  numFair := m.fairness.length
  stateAtom i s := m.evalStateAtomForm s (m.stateAtoms[i])
  actionAtom j s t := evalForm m.ops (m.lift s) (m.lift t) emptyEnv (m.actionAtoms[j])
  fairTaken k s t := evalForm m.ops (m.lift s) (m.lift t) emptyEnv (m.fairness[k]).stepForm
  fairStrong k := (m.fairness[k]).strong
  fairEnabledSpec k := m.evalFairEnabledForm (m.fairness[k]).enabledForm
  stateAtom_rename := fun _ hp i s => m.evalStateAtomForm_rename hp s (m.stateAtoms[i])
  actionAtom_rename := fun _ hp j s t => m.evalForm_lift_rename hp s t (m.actionAtoms[j])
  fairTaken_rename := fun _ hp k s t => m.evalForm_lift_rename hp s t (m.fairness[k]).stepForm
  fairEnabledSpec_rename := fun _ hp k => by
    cases h : (m.fairness[k]).enabledForm with
    | graphStep => trivial
    | rawAction => trivial
    | rawOther a => exact fun s t => m.evalForm_lift_rename hp s t a
    | statePred f => exact fun s => m.evalForm_lift_rename hp s s f

def concrete : System S := m.oq.system.toSystem
def reduced : System (QState m.oq) := m.oq.reduced
def constrainedConcrete : ConstrainedSystem S := m.oq.system
def constrainedReduced : ConstrainedSystem (QState m.oq) := m.oq.constrainedReduced
def project : S → QState m.oq := m.oq.symProject

theorem certificate : Certificate m.concrete m.reduced m.project :=
  m.oq.symmetry_certificate

theorem constrained_certificate : ConstrainedCertificate m.constrainedConcrete m.constrainedReduced m.project :=
  m.oq.symmetry_constrained_certificate

theorem optimization_correct :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ a, Reachable m.reduced a → m.reduced.safe a) :=
  m.oq.optimization_correct

theorem specification_correct :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ a, Reachable (withStuttering m.reduced) a → m.reduced.safe a) :=
  m.oq.specification_correct

theorem counterexample_lifts {a} (ha : Reachable m.reduced a) (bad : ¬ m.reduced.safe a) :
    ∃ s, Reachable m.concrete s ∧ m.project s = a ∧ ¬ m.concrete.safe s :=
  m.oq.counterexample_lifts ha bad

theorem deadlock_preserved (s : S) :
    (¬ ∃ t, m.concrete.next s t) ↔ (¬ ∃ a, m.reduced.next (m.project s) a) :=
  m.oq.deadlock_preserved s

theorem orbit_key_equivalent (s t : S) :
    m.project s = m.project t ↔ m.oq.Orbit s t :=
  m.oq.orbit_key_equivalent s t

theorem trace_projects (σ : Nat → S) (hσ : m.toTemporalSystem.ConcreteFairTrace σ) :
    let τ : Nat → QState m.oq := fun n => m.project (σ n)
    let lbl : Nat → StepLabel m.actionAtoms.length m.fairness.length :=
      fun n => m.toTemporalSystem.concreteLabel (σ n) (σ (n + 1))
    m.toTemporalSystem.QuotientFairTrace τ lbl ∧
      ∀ φ n, m.toTemporalSystem.evalConcreteLtl φ σ n ↔ m.toTemporalSystem.evalQuotientLtl φ τ lbl n :=
  m.toTemporalSystem.trace_projects σ hσ

theorem quotient_trace_lifts (τ : Nat → QState m.oq)
    (lbl : Nat → StepLabel m.actionAtoms.length m.fairness.length)
    (hτ : m.toTemporalSystem.QuotientFairTrace τ lbl) :
    ∃ σ : Nat → S,
      m.toTemporalSystem.ConcreteFairTrace σ ∧
      (∀ n, m.project (σ n) = τ n) ∧
      (∀ n, m.toTemporalSystem.stepMatchesLabel (σ n) (σ (n + 1)) (lbl n)) ∧
      (∀ φ n, m.toTemporalSystem.evalConcreteLtl φ σ n ↔ m.toTemporalSystem.evalQuotientLtl φ τ lbl n) :=
  m.toTemporalSystem.quotient_trace_lifts τ lbl hτ

theorem temporal_optimization_correct (φ : LtlFormula m.stateAtoms.length m.actionAtoms.length) :
    (∀ σ, m.toTemporalSystem.ConcreteFairTrace σ → m.toTemporalSystem.evalConcreteLtl φ σ 0) ↔
    (∀ τ lbl, m.toTemporalSystem.QuotientFairTrace τ lbl → m.toTemporalSystem.evalQuotientLtl φ τ lbl 0) :=
  m.toTemporalSystem.temporal_optimization_correct φ

theorem quotient_lasso_lifts
    (lasso : QuotientLasso m.toTemporalSystem)
    (hfair : m.toTemporalSystem.QuotientFairTrace lasso.trace lasso.labels)
    (orbit_cover : List S)
    (hcover : ∀ s', m.project s' = lasso.cycleEntry → s' ∈ orbit_cover) :
    ∃ (cl : ConcreteLasso S) (i j : Nat),
      i < j ∧
      j ≤ orbit_cover.length ∧
      cl.prefixLen = lasso.pref.length + i * lasso.cyc.length ∧
      cl.cycleLen = (j - i) * lasso.cyc.length ∧
      m.toTemporalSystem.ConcreteFairTrace cl.trace ∧
      (∀ n, m.project (cl.trace n) = lasso.trace n) ∧
      (∀ φ, m.toTemporalSystem.evalConcreteLtl φ cl.trace 0 ↔
        m.toTemporalSystem.evalQuotientLtl φ lasso.trace lasso.labels 0) :=
  m.toTemporalSystem.quotient_lasso_lifts lasso hfair orbit_cover hcover

theorem orbit_finite (q : QState m.oq) :
    ∃ orbit_cover : List S, ∀ s', m.project s' = q → s' ∈ orbit_cover :=
  m.toTemporalSystem.orbit_finite q

end FormModel

end

/-! ### Sort Separation Checker for `SymGroupKind::Int` Temporal Models -/

def checkStateAtomFormSort {d : Nat} {W : Type}
    (groupIsInt : Fin d → Bool) (atomPos : Nat → Option Nat) (varSort : W → SortTy d) :
    StateAtomForm d W → Bool
  | .pred f => checkFormSort groupIsInt atomPos varSort [] f
  | .enabled a => checkFormSort groupIsInt atomPos varSort [] a

def checkFairObligationSort {d : Nat} {W : Type}
    (groupIsInt : Fin d → Bool) (atomPos : Nat → Option Nat) (varSort : W → SortTy d)
    (f : FairObligation d W) : Bool :=
  checkFormSort groupIsInt atomPos varSort [] f.stepForm &&
  match f.enabledForm with
  | .graphStep | .rawAction => true
  | .rawOther a => checkFormSort groupIsInt atomPos varSort [] a
  | .statePred p => checkFormSort groupIsInt atomPos varSort [] p

def checkTemporalModelSorts {d : Nat} {W : Type}
    (groupIsInt : Fin d → Bool) (atomPos : Nat → Option Nat) (varSort : W → SortTy d)
    (initForm nextForm obsForm initObsForm constraintForm actionConstraintForm actionObsForm : Form d W)
    (stateAtoms : List (StateAtomForm d W))
    (actionAtoms : List (Form d W))
    (fairness : List (FairObligation d W)) : Bool :=
  checkModelSorts groupIsInt atomPos varSort
    initForm nextForm obsForm initObsForm constraintForm actionConstraintForm actionObsForm &&
  stateAtoms.all (checkStateAtomFormSort groupIsInt atomPos varSort) &&
  actionAtoms.all (checkFormSort groupIsInt atomPos varSort []) &&
  fairness.all (checkFairObligationSort groupIsInt atomPos varSort)

end TlxOptimization.TemporalSymRule

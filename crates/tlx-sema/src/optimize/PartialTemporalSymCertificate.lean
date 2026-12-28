/- Error-equivariant Emerson–Sistla temporal symmetry algebra over
`TlxOptimization.EquivRule.PartialEval`, `PartialEquivSymCertificate.lean`,
`OrbitQuotient.lean`, and `TemporalSymCertificate.lean`.

Reuses `evalFormP` (`PartialEval.lean`), `evalActionP`
(`PartialEquivSymCertificate.lean`), and `TemporalSymRule.TemporalSystem`
(`TemporalSymCertificate.lean`) directly without duplicating evaluators or
orbit-lasso proofs. Proves:
- equivariance of every safety and temporal runtime evaluation error
  (`initErr`, `stepErr`, `obsErr`, `initObsErr`, `constraintErr`,
  `actionConstraintErr`, `actionObsErr`, `stateAtomErr`, `actionAtomErr`,
  `fairTakenErr`, `fairEnabledErr`, `temporalErr`, and combined `errorAt`),
- reachable error equivalence between concrete and orbit-quotient systems
  (both unconstrained and constrained, including temporal atom/fairness errors),
- full LTL and `WF`/`SF` verdict equivalence (`temporal_optimization_correct`),
- explicit error-free fair trace lifting (`error_free_temporal_optimization_correct`),
- finite-orbit concrete lasso closure (`quotient_lasso_lifts`, `orbit_finite`). -/
set_option autoImplicit false
namespace TlxOptimization.PartialTemporalSymRule
open TlxOptimization EquivRule TemporalSymRule
noncomputable section

/-- Unified error-monadic temporal model over any permutation subgroup
`subgroup : PermSubgroup sizes` whose states `S` lift equivariantly into
`EquivRule.State W sizes A` (covering both full products via `lift := id`
and constant-stabilizing subgroups via `SubgroupSymRule.liftState`). -/
structure PartialFormModel {d : Nat} (sizes : Fin d → Nat) (S W A : Type) [HasNatAtom A] where
  subgroup : PermSubgroup sizes
  rename : GroupPerm sizes → S → S
  rename_identity : ∀ s, rename GroupPerm.identity s = s
  rename_then : ∀ p q s, rename (p.then q) s = rename q (rename p s)
  rename_inverse : ∀ p s, rename p.inverse (rename p s) = s
  ops : PartialAtomOps A
  lift : S → State W sizes A
  lift_rename : ∀ p, subgroup.mem p → ∀ s, lift (rename p s) = renameState p (lift s)
  initForm : Form d W
  nextForm : Form d W
  obsForm : Form d W
  initObsForm : Form d W := .truth true
  constraintForm : Form d W := .truth true
  actionConstraintForm : Form d W := .truth true
  actionObsForm : Form d W := .truth true
  stateAtoms : List (StateAtomForm d W)
  actionAtoms : List (Form d W)
  fairness : List (FairObligation d W)

namespace PartialFormModel
variable {d : Nat} {sizes : Fin d → Nat} {S W A : Type} [HasNatAtom A]
  (m : PartialFormModel sizes S W A)

private theorem rename_right (p : GroupPerm sizes) (s : S) :
    m.rename p (m.rename p.inverse s) = s := by
  have h := m.rename_inverse p.inverse s
  have hinv : p.inverse.inverse = p := rfl
  rwa [hinv] at h

private theorem formP_lift_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p)
    (s t : S) (f : Form d W) :
    evalFormP m.ops (m.lift (m.rename p s)) (m.lift (m.rename p t)) emptyEnv f =
      evalFormP m.ops (m.lift s) (m.lift t) emptyEnv f := by
  rw [m.lift_rename p hp s, m.lift_rename p hp t]
  have h := evalFormP_equivariant p m.ops (m.lift s) (m.lift t) emptyEnv f
  rwa [renameEnv_empty] at h

private theorem actionP_lift_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p)
    (s t : S) (f : Form d W) :
    evalActionP m.ops (m.lift (m.rename p s)) (m.lift (m.rename p t)) emptyEnv f =
      evalActionP m.ops (m.lift s) (m.lift t) emptyEnv f := by
  rw [m.lift_rename p hp s, m.lift_rename p hp t]
  have h := evalActionP_equivariant p m.ops (m.lift s) (m.lift t) emptyEnv f
  rwa [renameEnv_empty] at h

def concrete : System S where
  initial s := (evalActionP m.ops (m.lift s) (m.lift s) emptyEnv m.initForm).1 = true
  next s t := (evalActionP m.ops (m.lift s) (m.lift t) emptyEnv m.nextForm).1 = true
  safe s := evalFormP m.ops (m.lift s) (m.lift s) emptyEnv m.obsForm = some true

def constrainedConcrete : ConstrainedSystem S where
  toSystem := m.concrete
  initSafe s := evalFormP m.ops (m.lift s) (m.lift s) emptyEnv m.initObsForm = some true
  constraint s := evalFormP m.ops (m.lift s) (m.lift s) emptyEnv m.constraintForm = some true
  actionConstraint s t := evalFormP m.ops (m.lift s) (m.lift t) emptyEnv m.actionConstraintForm = some true
  actionSafe s t := evalFormP m.ops (m.lift s) (m.lift t) emptyEnv m.actionObsForm = some true

theorem init_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s : S) :
    m.concrete.initial (m.rename p s) ↔ m.concrete.initial s := by
  dsimp only [concrete]; rw [m.actionP_lift_rename hp s s m.initForm]

theorem next_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s t : S) :
    m.concrete.next (m.rename p s) (m.rename p t) ↔ m.concrete.next s t := by
  dsimp only [concrete]; rw [m.actionP_lift_rename hp s t m.nextForm]

theorem safe_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s : S) :
    m.concrete.safe (m.rename p s) ↔ m.concrete.safe s := by
  dsimp only [concrete]; rw [m.formP_lift_rename hp s s m.obsForm]

theorem initSafe_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s : S) :
    m.constrainedConcrete.initSafe (m.rename p s) ↔ m.constrainedConcrete.initSafe s := by
  dsimp only [constrainedConcrete]; rw [m.formP_lift_rename hp s s m.initObsForm]

theorem constraint_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s : S) :
    m.constrainedConcrete.constraint (m.rename p s) ↔ m.constrainedConcrete.constraint s := by
  dsimp only [constrainedConcrete]; rw [m.formP_lift_rename hp s s m.constraintForm]

theorem actionConstraint_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s t : S) :
    m.constrainedConcrete.actionConstraint (m.rename p s) (m.rename p t) ↔
      m.constrainedConcrete.actionConstraint s t := by
  dsimp only [constrainedConcrete]; rw [m.formP_lift_rename hp s t m.actionConstraintForm]

theorem actionSafe_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s t : S) :
    m.constrainedConcrete.actionSafe (m.rename p s) (m.rename p t) ↔
      m.constrainedConcrete.actionSafe s t := by
  dsimp only [constrainedConcrete]; rw [m.formP_lift_rename hp s t m.actionObsForm]

def oq : OrbitQuotient sizes S where
  subgroup := m.subgroup
  system := m.constrainedConcrete
  rename := m.rename
  rename_identity := m.rename_identity
  rename_then := m.rename_then
  rename_inverse := m.rename_inverse
  next_rename := fun _ hp s t h => (m.next_rename hp s t).mpr h
  safe_rename := fun _ hp s => m.safe_rename hp s
  initSafe_rename := fun _ hp s => m.initSafe_rename hp s
  constraint_rename := fun _ hp s => m.constraint_rename hp s
  actionConstraint_rename := fun _ hp s t => m.actionConstraint_rename hp s t
  actionSafe_rename := fun _ hp s t => m.actionSafe_rename hp s t

def reduced : System (QState m.oq) := m.oq.reduced
def constrainedReduced : ConstrainedSystem (QState m.oq) := m.oq.constrainedReduced
def project : S → QState m.oq := m.oq.symProject

/-! ### Partial Temporal Atom and Fairness Semantics -/

def evalStateAtomP (s : S) : StateAtomForm d W → Prop
  | .pred f => evalFormP m.ops (m.lift s) (m.lift s) emptyEnv f = some true
  | .enabled a => ∃ t : S, (evalActionP m.ops (m.lift s) (m.lift t) emptyEnv a).1 = true

theorem evalStateAtomP_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p)
    (s : S) (sa : StateAtomForm d W) :
    m.evalStateAtomP (m.rename p s) sa ↔ m.evalStateAtomP s sa := by
  cases sa with
  | pred f =>
      dsimp only [evalStateAtomP]
      rw [m.formP_lift_rename hp s s f]
  | enabled a =>
      have hinv := m.subgroup.mem_inverse p hp
      constructor
      · rintro ⟨t', ht'⟩
        refine ⟨m.rename p.inverse t', ?_⟩
        have h := m.actionP_lift_rename hinv (m.rename p s) t' a
        rw [m.rename_inverse p s] at h
        exact (congrArg Prod.fst h).trans ht'
      · rintro ⟨t, ht⟩
        exact ⟨m.rename p t, (congrArg Prod.fst (m.actionP_lift_rename hp s t a)).trans ht⟩

def evalFairEnabledP : FairEnabledForm d W → FairEnabledSpec S
  | .graphStep => .graphStep
  | .rawAction => .rawAction
  | .rawOther a => .rawOther (fun s t => (evalActionP m.ops (m.lift s) (m.lift t) emptyEnv a).1 = true)
  | .statePred f => .statePred (fun s => evalFormP m.ops (m.lift s) (m.lift s) emptyEnv f = some true)

def toTemporalSystem : TemporalSystem sizes S where
  oq := m.oq
  numStateAtoms := m.stateAtoms.length
  numActionAtoms := m.actionAtoms.length
  numFair := m.fairness.length
  stateAtom i s := m.evalStateAtomP s (m.stateAtoms[i])
  actionAtom j s t := evalFormP m.ops (m.lift s) (m.lift t) emptyEnv (m.actionAtoms[j]) = some true
  fairTaken k s t := (evalActionP m.ops (m.lift s) (m.lift t) emptyEnv (m.fairness[k]).stepForm).1 = true
  fairStrong k := (m.fairness[k]).strong
  fairEnabledSpec k := m.evalFairEnabledP (m.fairness[k]).enabledForm
  stateAtom_rename := fun _ hp i s => m.evalStateAtomP_rename hp s (m.stateAtoms[i])
  actionAtom_rename := fun _ hp j s t => by dsimp only [oq]; rw [m.formP_lift_rename hp s t]
  fairTaken_rename := fun _ hp k s t => by dsimp only [oq]; rw [m.actionP_lift_rename hp s t]
  fairEnabledSpec_rename := fun _ hp k => by
    cases h : (m.fairness[k]).enabledForm with
    | graphStep => trivial
    | rawAction => trivial
    | rawOther a => exact fun s t => by dsimp only [oq]; rw [m.actionP_lift_rename hp s t a]
    | statePred f => exact fun s => by dsimp only [oq]; rw [m.formP_lift_rename hp s s f]

/-! ### Safety and Temporal Runtime Error Equivariance -/

def initErr (s : S) : Prop :=
  (evalActionP m.ops (m.lift s) (m.lift s) emptyEnv m.initForm).2 = true

def stepErr (s : S) : Prop :=
  ∃ t : S, (evalActionP m.ops (m.lift s) (m.lift t) emptyEnv m.nextForm).2 = true

def obsErr (s : S) : Prop :=
  evalFormP m.ops (m.lift s) (m.lift s) emptyEnv m.obsForm = none

def initObsErr (s : S) : Prop :=
  evalFormP m.ops (m.lift s) (m.lift s) emptyEnv m.initObsForm = none

def constraintErr (s : S) : Prop :=
  evalFormP m.ops (m.lift s) (m.lift s) emptyEnv m.constraintForm = none

def actionConstraintErr (s t : S) : Prop :=
  evalFormP m.ops (m.lift s) (m.lift t) emptyEnv m.actionConstraintForm = none

def actionObsErr (s t : S) : Prop :=
  evalFormP m.ops (m.lift s) (m.lift t) emptyEnv m.actionObsForm = none

def stateAtomErr (s : S) : StateAtomForm d W → Prop
  | .pred f => evalFormP m.ops (m.lift s) (m.lift s) emptyEnv f = none
  | .enabled a => ∃ t : S, (evalActionP m.ops (m.lift s) (m.lift t) emptyEnv a).2 = true

def actionAtomErr (s t : S) (f : Form d W) : Prop :=
  evalFormP m.ops (m.lift s) (m.lift t) emptyEnv f = none

def fairTakenErr (s t : S) (fair : FairObligation d W) : Prop :=
  (evalActionP m.ops (m.lift s) (m.lift t) emptyEnv fair.stepForm).2 = true

def fairEnabledErr (s : S) (fair : FairObligation d W) : Prop :=
  match fair.enabledForm with
  | .graphStep => ∃ t : S, m.toTemporalSystem.rawOrStutter s t ∧ m.fairTakenErr s t fair
  | .rawAction => ∃ t : S, (evalActionP m.ops (m.lift s) (m.lift t) emptyEnv fair.stepForm).2 = true
  | .rawOther a => ∃ t : S, (evalActionP m.ops (m.lift s) (m.lift t) emptyEnv a).2 = true
  | .statePred f => evalFormP m.ops (m.lift s) (m.lift s) emptyEnv f = none

def temporalStateErr (s : S) : Prop :=
  (∃ i : Fin m.stateAtoms.length, m.stateAtomErr s (m.stateAtoms[i])) ∨
  (∃ k : Fin m.fairness.length, m.fairEnabledErr s (m.fairness[k]))

def temporalStepErr (s t : S) : Prop :=
  (∃ j : Fin m.actionAtoms.length, m.actionAtomErr s t (m.actionAtoms[j])) ∨
  (∃ k : Fin m.fairness.length, m.fairTakenErr s t (m.fairness[k]))

/-- Any temporal atom or fairness evaluation error observable at admitted state `s`
(state atoms, `ENABLED` checks, and action/fairness labels along any admitted or
stuttering step out of `s`). -/
def temporalErr (s : S) : Prop :=
  m.temporalStateErr s ∨ ∃ t : S, m.toTemporalSystem.admittedOrStutter s t ∧ m.temporalStepErr s t

/-- Complete per-state runtime evaluation error predicate (safety + temporal). -/
def errorAt (s : S) : Prop :=
  m.initErr s ∨ m.stepErr s ∨ m.obsErr s ∨ m.temporalErr s

def initCheckErr (s : S) : Prop :=
  m.obsErr s ∨ m.initObsErr s ∨ m.constraintErr s

def constrainedStepErr (s : S) : Prop :=
  m.stepErr s ∨
    (∃ t : S, m.concrete.next s t ∧
      (m.obsErr t ∨ m.actionObsErr s t ∨ m.constraintErr t ∨
        (m.constrainedConcrete.constraint t ∧ m.actionConstraintErr s t))) ∨
    m.temporalErr s

private theorem exists_actionErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p)
    (s : S) (f : Form d W) :
    (∃ t : S, (evalActionP m.ops (m.lift (m.rename p s)) (m.lift t) emptyEnv f).2 = true) ↔
      (∃ t : S, (evalActionP m.ops (m.lift s) (m.lift t) emptyEnv f).2 = true) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨m.rename p.inverse t, ?_⟩
    have hn := m.actionP_lift_rename hp s (m.rename p.inverse t) f
    rw [m.rename_right p t] at hn
    exact (congrArg Prod.snd hn).symm.trans ht
  · rintro ⟨t, ht⟩
    exact ⟨m.rename p t, (congrArg Prod.snd (m.actionP_lift_rename hp s t f)).trans ht⟩

theorem initErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s : S) :
    m.initErr (m.rename p s) ↔ m.initErr s := by
  dsimp only [initErr]; rw [m.actionP_lift_rename hp s s m.initForm]

theorem stepErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s : S) :
    m.stepErr (m.rename p s) ↔ m.stepErr s :=
  m.exists_actionErr_rename hp s m.nextForm

theorem obsErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s : S) :
    m.obsErr (m.rename p s) ↔ m.obsErr s := by
  dsimp only [obsErr]; rw [m.formP_lift_rename hp s s m.obsForm]

theorem initObsErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s : S) :
    m.initObsErr (m.rename p s) ↔ m.initObsErr s := by
  dsimp only [initObsErr]; rw [m.formP_lift_rename hp s s m.initObsForm]

theorem constraintErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s : S) :
    m.constraintErr (m.rename p s) ↔ m.constraintErr s := by
  dsimp only [constraintErr]; rw [m.formP_lift_rename hp s s m.constraintForm]

theorem actionConstraintErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s t : S) :
    m.actionConstraintErr (m.rename p s) (m.rename p t) ↔ m.actionConstraintErr s t := by
  dsimp only [actionConstraintErr]; rw [m.formP_lift_rename hp s t m.actionConstraintForm]

theorem actionObsErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s t : S) :
    m.actionObsErr (m.rename p s) (m.rename p t) ↔ m.actionObsErr s t := by
  dsimp only [actionObsErr]; rw [m.formP_lift_rename hp s t m.actionObsForm]

theorem stateAtomErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p)
    (s : S) (sa : StateAtomForm d W) :
    m.stateAtomErr (m.rename p s) sa ↔ m.stateAtomErr s sa := by
  cases sa with
  | pred f => dsimp only [stateAtomErr]; rw [m.formP_lift_rename hp s s f]
  | enabled a => exact m.exists_actionErr_rename hp s a

theorem actionAtomErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p)
    (s t : S) (f : Form d W) :
    m.actionAtomErr (m.rename p s) (m.rename p t) f ↔ m.actionAtomErr s t f := by
  dsimp only [actionAtomErr]; rw [m.formP_lift_rename hp s t f]

theorem fairTakenErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p)
    (s t : S) (fair : FairObligation d W) :
    m.fairTakenErr (m.rename p s) (m.rename p t) fair ↔ m.fairTakenErr s t fair := by
  dsimp only [fairTakenErr]; rw [m.actionP_lift_rename hp s t fair.stepForm]

theorem fairEnabledErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p)
    (s : S) (fair : FairObligation d W) :
    m.fairEnabledErr (m.rename p s) fair ↔ m.fairEnabledErr s fair := by
  unfold fairEnabledErr
  cases fair.enabledForm with
  | graphStep =>
      constructor
      · rintro ⟨t, hstep, herr⟩
        let u := m.rename p.inverse t
        have hrt : m.rename p u = t := m.rename_right p t
        rw [← hrt] at hstep herr
        exact ⟨u, (m.toTemporalSystem.rawOrStutter_rename hp s u).mp hstep,
          (m.fairTakenErr_rename hp s u fair).mp herr⟩
      · rintro ⟨t, hstep, herr⟩
        exact ⟨m.rename p t, (m.toTemporalSystem.rawOrStutter_rename hp s t).mpr hstep,
          (m.fairTakenErr_rename hp s t fair).mpr herr⟩
  | rawAction => exact m.exists_actionErr_rename hp s fair.stepForm
  | rawOther a => exact m.exists_actionErr_rename hp s a
  | statePred f => dsimp only; rw [m.formP_lift_rename hp s s f]

theorem temporalStateErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s : S) :
    m.temporalStateErr (m.rename p s) ↔ m.temporalStateErr s :=
  or_congr
    (exists_congr fun i => m.stateAtomErr_rename hp s (m.stateAtoms[i]))
    (exists_congr fun k => m.fairEnabledErr_rename hp s (m.fairness[k]))

theorem temporalStepErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s t : S) :
    m.temporalStepErr (m.rename p s) (m.rename p t) ↔ m.temporalStepErr s t :=
  or_congr
    (exists_congr fun j => m.actionAtomErr_rename hp s t (m.actionAtoms[j]))
    (exists_congr fun k => m.fairTakenErr_rename hp s t (m.fairness[k]))

theorem temporalErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s : S) :
    m.temporalErr (m.rename p s) ↔ m.temporalErr s := by
  unfold temporalErr
  refine or_congr (m.temporalStateErr_rename hp s) ?_
  constructor
  · rintro ⟨t, hstep, herr⟩
    let u := m.rename p.inverse t
    have hrt : m.rename p u = t := m.rename_right p t
    rw [← hrt] at hstep herr
    exact ⟨u, (m.toTemporalSystem.admittedOrStutter_rename hp s u).mp hstep,
      (m.temporalStepErr_rename hp s u).mp herr⟩
  · rintro ⟨t, hstep, herr⟩
    exact ⟨m.rename p t, (m.toTemporalSystem.admittedOrStutter_rename hp s t).mpr hstep,
      (m.temporalStepErr_rename hp s t).mpr herr⟩

theorem errorAt_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s : S) :
    m.errorAt (m.rename p s) ↔ m.errorAt s := by
  unfold errorAt
  exact or_congr (m.initErr_rename hp s)
    (or_congr (m.stepErr_rename hp s) (or_congr (m.obsErr_rename hp s) (m.temporalErr_rename hp s)))

theorem initCheckErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s : S) :
    m.initCheckErr (m.rename p s) ↔ m.initCheckErr s := by
  unfold initCheckErr
  exact or_congr (m.obsErr_rename hp s) (or_congr (m.initObsErr_rename hp s) (m.constraintErr_rename hp s))

theorem constrainedStepErr_rename {p : GroupPerm sizes} (hp : m.subgroup.mem p) (s : S) :
    m.constrainedStepErr (m.rename p s) ↔ m.constrainedStepErr s := by
  unfold constrainedStepErr
  refine or_congr (m.stepErr_rename hp s) (or_congr ?_ (m.temporalErr_rename hp s))
  constructor
  · rintro ⟨t, hn, herr⟩
    let u := m.rename p.inverse t
    have hrt : m.rename p u = t := m.rename_right p t
    rw [← hrt] at hn herr
    refine ⟨u, (m.next_rename hp s u).mp hn, ?_⟩
    rcases herr with ho | hao | hc | ⟨hct, hac⟩
    · exact Or.inl ((m.obsErr_rename hp u).mp ho)
    · exact Or.inr (Or.inl ((m.actionObsErr_rename hp s u).mp hao))
    · exact Or.inr (Or.inr (Or.inl ((m.constraintErr_rename hp u).mp hc)))
    · exact Or.inr (Or.inr (Or.inr ⟨(m.constraint_rename hp u).mp hct, (m.actionConstraintErr_rename hp s u).mp hac⟩))
  · rintro ⟨t, hn, herr⟩
    refine ⟨m.rename p t, (m.next_rename hp s t).mpr hn, ?_⟩
    rcases herr with ho | hao | hc | ⟨hct, hac⟩
    · exact Or.inl ((m.obsErr_rename hp t).mpr ho)
    · exact Or.inr (Or.inl ((m.actionObsErr_rename hp s t).mpr hao))
    · exact Or.inr (Or.inr (Or.inl ((m.constraintErr_rename hp t).mpr hc)))
    · exact Or.inr (Or.inr (Or.inr ⟨(m.constraint_rename hp t).mpr hct, (m.actionConstraintErr_rename hp s t).mpr hac⟩))

/-! ### Quotient Error Predicates and Preservation Theorems -/

def reducedInitErr (q : QState m.oq) : Prop :=
  Quotient.liftOn q m.initErr (by
    rintro a b ⟨p, hp, rfl⟩
    exact propext (m.initErr_rename hp a).symm)

def reducedErrorAt (q : QState m.oq) : Prop :=
  Quotient.liftOn q m.errorAt (by
    rintro a b ⟨p, hp, rfl⟩
    exact propext (m.errorAt_rename hp a).symm)

def reducedTemporalErr (q : QState m.oq) : Prop :=
  Quotient.liftOn q m.temporalErr (by
    rintro a b ⟨p, hp, rfl⟩
    exact propext (m.temporalErr_rename hp a).symm)

def reducedInitCheckErr (q : QState m.oq) : Prop :=
  Quotient.liftOn q m.initCheckErr (by
    rintro a b ⟨p, hp, rfl⟩
    exact propext (m.initCheckErr_rename hp a).symm)

def reducedConstrainedStepErr (q : QState m.oq) : Prop :=
  Quotient.liftOn q m.constrainedStepErr (by
    rintro a b ⟨p, hp, rfl⟩
    exact propext (m.constrainedStepErr_rename hp a).symm)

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

theorem init_error_preserved :
    (∃ s, m.initErr s) ↔ (∃ a, m.reducedInitErr a) := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨m.project s, hs⟩
  · rintro ⟨a, ha⟩
    exact Quotient.inductionOn a (fun s hs => ⟨s, hs⟩) ha

theorem error_preserved (s : S) :
    m.errorAt s ↔ m.reducedErrorAt (m.project s) := Iff.rfl

theorem error_reachable_preserved :
    (∃ s, Reachable m.concrete s ∧ m.errorAt s) ↔
    (∃ a, Reachable m.reduced a ∧ m.reducedErrorAt a) :=
  ⟨fun ⟨s, hs, herr⟩ => ⟨m.project s, reachable_forward m.certificate hs, herr⟩,
   fun ⟨_, ha, herr⟩ =>
     let ⟨s, hs, hs_eq⟩ := reachable_backward m.certificate ha
     ⟨s, hs, (m.error_preserved s).mpr (hs_eq ▸ herr)⟩⟩

theorem temporal_error_reachable_preserved :
    (∃ s, AdmittedReachable m.constrainedConcrete s ∧ m.temporalErr s) ↔
    (∃ a, AdmittedReachable m.constrainedReduced a ∧ m.reducedTemporalErr a) :=
  ⟨fun ⟨s, hs, herr⟩ => ⟨m.project s, admitted_reachable_forward m.constrained_certificate hs, herr⟩,
   fun ⟨_, ha, herr⟩ => by
     obtain ⟨s, hs, hs_eq⟩ := admitted_reachable_backward m.constrained_certificate ha
     rw [← hs_eq] at herr
     exact ⟨s, hs, herr⟩⟩

theorem constrained_error_reachable_preserved :
    ((∃ s, m.initErr s) ∨
     (∃ s, m.concrete.initial s ∧ m.initCheckErr s) ∨
     (∃ s, AdmittedReachable m.constrainedConcrete s ∧ m.constrainedStepErr s)) ↔
    ((∃ a, m.reducedInitErr a) ∨
     (∃ a, m.reduced.initial a ∧ m.reducedInitCheckErr a) ∨
     (∃ a, AdmittedReachable m.constrainedReduced a ∧ m.reducedConstrainedStepErr a)) := by
  refine or_congr m.init_error_preserved (or_congr ?_ ?_)
  · constructor
    · rintro ⟨s, hi, herr⟩
      exact ⟨m.project s, (m.certificate.initial _).mpr ⟨s, hi, rfl⟩, herr⟩
    · rintro ⟨a, ha, herr⟩
      obtain ⟨s, hi, hs_eq⟩ := (m.certificate.initial a).mp ha
      rw [← hs_eq] at herr
      exact ⟨s, hi, herr⟩
  · constructor
    · rintro ⟨s, hs, herr⟩
      exact ⟨m.project s, admitted_reachable_forward m.constrained_certificate hs, herr⟩
    · rintro ⟨a, ha, herr⟩
      obtain ⟨s, hs, hs_eq⟩ := admitted_reachable_backward m.constrained_certificate ha
      rw [← hs_eq] at herr
      exact ⟨s, hs, herr⟩

/-! ### Orbit-Quotient Fair Trace & Lasso Lifting (Error-Free & General) -/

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

/-- On error-free runs (`∀ n, ¬ errorAt (σ n)`), concrete fair trace satisfaction
matches quotient fair trace satisfaction for every stuttering-invariant LTL formula. -/
theorem error_free_temporal_optimization_correct (φ : LtlFormula m.stateAtoms.length m.actionAtoms.length) :
    (∀ σ, m.toTemporalSystem.ConcreteFairTrace σ → (∀ n, ¬ m.errorAt (σ n)) →
      m.toTemporalSystem.evalConcreteLtl φ σ 0) ↔
    (∀ τ lbl, m.toTemporalSystem.QuotientFairTrace τ lbl → (∀ n, ¬ m.reducedErrorAt (τ n)) →
      m.toTemporalSystem.evalQuotientLtl φ τ lbl 0) := by
  constructor
  · intro hconc τ lbl hτ hnoerr
    obtain ⟨σ, hσ, hproj, _, heval⟩ := m.quotient_trace_lifts τ lbl hτ
    have hnoerr_c : ∀ n, ¬ m.errorAt (σ n) := fun n herr =>
      hnoerr n ((hproj n) ▸ (m.error_preserved (σ n)).mp herr)
    exact (heval φ 0).mp (hconc σ hσ hnoerr_c)
  · intro hquot σ hσ hnoerr
    obtain ⟨hτ, heval⟩ := m.trace_projects σ hσ
    have hnoerr_q : ∀ n, ¬ m.reducedErrorAt (m.project (σ n)) := fun n herr =>
      hnoerr n ((m.error_preserved (σ n)).mpr herr)
    exact (heval φ 0).mpr (hquot _ _ hτ hnoerr_q)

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

end PartialFormModel

end
end TlxOptimization.PartialTemporalSymRule

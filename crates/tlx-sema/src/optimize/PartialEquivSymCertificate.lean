/- Action-enumeration semantics and quotient preservation for error-monadic
`PartialModel` (`PartialEval.lean`, `EquivSymCertificate.lean`,
`OrbitQuotient.lean`): models exhaustive action disjunction and existential
enumeration alongside value-level formulas, delegates plain and constrained
orbit-quotient preservation to `OrbitQuotient`, and proves reachable runtime
error preservation (unconstrained and constrained, including Init, Next,
INVARIANT, implied-init PROPERTY, CONSTRAINT, ACTION_CONSTRAINT, and action
PROPERTY) under the full orbit quotient. -/
set_option autoImplicit false
namespace TlxOptimization.EquivRule
noncomputable section
open TlxOptimization

/-- Action-enumeration partial evaluator returning `(holds, hasErr)`:
    unlike short-circuiting boolean `evalFormP`, action-position disjunction
    (`disj`) and existential (`some`) enumerate every branch/witness so an
    enabled disjunct/witness never masks a runtime error in a sibling branch. -/
def evalActionP {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : PartialAtomOps A) (s t : State V sizes A) (env : Env sizes A) :
    Form d V → Bool × Bool
  | .conj a b =>
      let ra := evalActionP ops s t env a
      let rb := evalActionP ops s t env b
      (ra.1 && rb.1, ra.2 || (ra.1 && rb.2))
  | .disj a b =>
      let ra := evalActionP ops s t env a
      let rb := evalActionP ops s t env b
      (ra.1 || rb.1, ra.2 || rb.2)
  | .impl a b =>
      match evalFormP ops s t env a with
      | none => (false, true)
      | some false => (true, false)
      | some true => evalActionP ops s t env b
  | .ite cond yes no =>
      match evalFormP ops s t env cond with
      | none => (false, true)
      | some true => evalActionP ops s t env yes
      | some false => evalActionP ops s t env no
  | .letBind val body =>
      match evalExprP ops s t env val with
      | none => (false, true)
      | some vv => evalActionP ops s t (push env vv) body
  | .some dom body =>
      match evalSetPredP ops s t env dom with
      | none => (false, true)
      | some D =>
          (@decide (∃ v, D v ∧ (evalActionP ops s t (push env v) body).1 = true) (Classical.propDecidable _),
           @decide (∃ v, D v ∧ (evalActionP ops s t (push env v) body).2 = true) (Classical.propDecidable _))
  | .all dom body =>
      match evalSetPredP ops s t env dom with
      | none => (false, true)
      | some D =>
          @ite _ (∀ v, D v → ∃ r, v = liftKeyFree r) (Classical.propDecidable _)
            (ops.scanAllActionKeyFree (fun r => D (liftKeyFree r))
              (fun r => evalActionP ops s t (push env (liftKeyFree r)) body))
            (@decide (∀ v, D v → (evalActionP ops s t (push env v) body).1 = true) (Classical.propDecidable _),
             @decide (∃ v, D v ∧ (evalActionP ops s t (push env v) body).2 = true) (Classical.propDecidable _))
  | f =>
      match evalFormP ops s t env f with
      | some true => (true, false)
      | some false => (false, false)
      | none => (false, true)

private theorem exists_pred_rename_iff {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (D : Val sizes A → Prop) (f f' : Val sizes A → Bool)
    (hf : ∀ v, f' (renameVal p v) = f v) :
    (∃ v, renamePred p D v ∧ f' v = true) ↔ (∃ v, D v ∧ f v = true) := by
  constructor
  · rintro ⟨v, hv, ht⟩
    refine ⟨renameVal p.inverse v, hv, ?_⟩
    have hb := hf (renameVal p.inverse v)
    rw [renameVal_right] at hb
    exact hb.symm.trans ht
  · rintro ⟨v, hv, ht⟩
    refine ⟨renameVal p v, ?_, (hf v).trans ht⟩
    dsimp only [renamePred]
    rwa [renameVal_inverse]

private theorem forall_pred_rename_iff {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (D : Val sizes A → Prop) (f f' : Val sizes A → Bool)
    (hf : ∀ v, f' (renameVal p v) = f v) :
    (∀ v, renamePred p D v → f' v = true) ↔ (∀ v, D v → f v = true) := by
  constructor
  · intro h v hv
    have h1 := h (renameVal p v) (by dsimp only [renamePred]; rwa [renameVal_inverse])
    rwa [hf v] at h1
  · intro h v hv
    have hb := hf (renameVal p.inverse v)
    rw [renameVal_right] at hb
    exact hb.trans (h _ hv)

theorem evalActionP_equivariant {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (ops : PartialAtomOps A) (s t : State V sizes A) (env : Env sizes A) :
    ∀ f : Form d V,
      evalActionP ops (renameState p s) (renameState p t) (renameEnv p env) f =
        evalActionP ops s t env f
  | .conj a b => by
      simp only [evalActionP, evalActionP_equivariant p ops s t env a,
        evalActionP_equivariant p ops s t env b]
  | .disj a b => by
      simp only [evalActionP, evalActionP_equivariant p ops s t env a,
        evalActionP_equivariant p ops s t env b]
  | .impl a b => by
      simp only [evalActionP, evalFormP_equivariant p ops s t env a]
      cases evalFormP ops s t env a with
      | none => rfl
      | some ba =>
        cases ba with
        | false => rfl
        | true => exact evalActionP_equivariant p ops s t env b
  | .ite cond yes no => by
      simp only [evalActionP, evalFormP_equivariant p ops s t env cond]
      cases evalFormP ops s t env cond with
      | none => rfl
      | some bc =>
        cases bc with
        | true => exact evalActionP_equivariant p ops s t env yes
        | false => exact evalActionP_equivariant p ops s t env no
  | .letBind val body => by
      simp only [evalActionP, evalExprP_equivariant p ops s t env val]
      cases evalExprP ops s t env val with
      | none => rfl
      | some vv =>
        dsimp only [Option.map]
        rw [← renameEnv_push]
        exact evalActionP_equivariant p ops s t (push env vv) body
  | .some dom body => by
      simp only [evalActionP, evalSetPredP_equivariant p ops s t env dom]
      cases evalSetPredP ops s t env dom with
      | none => rfl
      | some D =>
        dsimp only [Option.map]
        have hbody : ∀ v, evalActionP ops (renameState p s) (renameState p t)
            (push (renameEnv p env) (renameVal p v)) body =
            evalActionP ops s t (push env v) body := fun v => by
          rw [← renameEnv_push]
          exact evalActionP_equivariant p ops s t (push env v) body
        have h1 : (∃ v, renamePred p D v ∧ (evalActionP ops (renameState p s) (renameState p t)
            (push (renameEnv p env) v) body).1 = true) ↔
            (∃ v, D v ∧ (evalActionP ops s t (push env v) body).1 = true) :=
          exists_pred_rename_iff p D _ _ (fun v => congrArg Prod.fst (hbody v))
        have h2 : (∃ v, renamePred p D v ∧ (evalActionP ops (renameState p s) (renameState p t)
            (push (renameEnv p env) v) body).2 = true) ↔
            (∃ v, D v ∧ (evalActionP ops s t (push env v) body).2 = true) :=
          exists_pred_rename_iff p D _ _ (fun v => congrArg Prod.snd (hbody v))
        exact Prod.ext
          (by simp only [decide_eq_decide]; exact h1)
          (by simp only [decide_eq_decide]; exact h2)
  | .all dom body => by
      simp only [evalActionP, evalSetPredP_equivariant p ops s t env dom]
      cases evalSetPredP ops s t env dom with
      | none => rfl
      | some D =>
        dsimp only [Option.map]
        have hbody : ∀ v, evalActionP ops (renameState p s) (renameState p t)
            (push (renameEnv p env) (renameVal p v)) body =
            evalActionP ops s t (push env v) body := fun v => by
          rw [← renameEnv_push]
          exact evalActionP_equivariant p ops s t (push env v) body
        have hkf : (∀ v, renamePred p D v → ∃ r, v = liftKeyFree r) ↔
            (∀ v, D v → ∃ r, v = liftKeyFree r) := isKeyFreePred_rename p D
        have hdom_kf : (fun r => renamePred p D (liftKeyFree r)) = (fun r => D (liftKeyFree r)) := by
          funext r; dsimp only [renamePred]; rw [liftKeyFree_rename]
        have hfn_kf : (fun r => evalActionP ops (renameState p s) (renameState p t)
            (push (renameEnv p env) (liftKeyFree r)) body) =
            (fun r => evalActionP ops s t (push env (liftKeyFree r)) body) := by
          funext r
          have h := hbody (liftKeyFree r)
          rwa [liftKeyFree_rename] at h
        have h1 : (∀ v, renamePred p D v → (evalActionP ops (renameState p s) (renameState p t)
            (push (renameEnv p env) v) body).1 = true) ↔
            (∀ v, D v → (evalActionP ops s t (push env v) body).1 = true) :=
          forall_pred_rename_iff p D _ _ (fun v => congrArg Prod.fst (hbody v))
        have h2 : (∃ v, renamePred p D v ∧ (evalActionP ops (renameState p s) (renameState p t)
            (push (renameEnv p env) v) body).2 = true) ↔
            (∃ v, D v ∧ (evalActionP ops s t (push env v) body).2 = true) :=
          exists_pred_rename_iff p D _ _ (fun v => congrArg Prod.snd (hbody v))
        rw [propext hkf]
        split
        · rw [hdom_kf, hfn_kf]
        · exact Prod.ext
            (by simp only [decide_eq_decide]; exact h1)
            (by simp only [decide_eq_decide]; exact h2)
  | .truth b => by simp only [evalActionP, evalFormP_equivariant p ops s t env (.truth b)]
  | .ofExpr e => by simp only [evalActionP, evalFormP_equivariant p ops s t env (.ofExpr e)]
  | .eq a b => by simp only [evalActionP, evalFormP_equivariant p ops s t env (.eq a b)]
  | .mem a b => by simp only [evalActionP, evalFormP_equivariant p ops s t env (.mem a b)]
  | .subsetEq a b => by simp only [evalActionP, evalFormP_equivariant p ops s t env (.subsetEq a b)]
  | .isFiniteSet e => by simp only [evalActionP, evalFormP_equivariant p ops s t env (.isFiniteSet e)]
  | .isABag b => by simp only [evalActionP, evalFormP_equivariant p ops s t env (.isABag b)]
  | .bagIn a b => by simp only [evalActionP, evalFormP_equivariant p ops s t env (.bagIn a b)]
  | .sqSubseteq a b => by simp only [evalActionP, evalFormP_equivariant p ops s t env (.sqSubseteq a b)]
  | .neg a => by simp only [evalActionP, evalFormP_equivariant p ops s t env (.neg a)]
  | .iff a b => by simp only [evalActionP, evalFormP_equivariant p ops s t env (.iff a b)]
  | .atomRel id args => by simp only [evalActionP, evalFormP_equivariant p ops s t env (.atomRel id args)]

structure PartialModel (d : Nat) (sizes : Fin d → Nat) (V A : Type) where
  ops : PartialAtomOps A
  initForm : Form d V
  nextForm : Form d V
  obsForm : Form d V
  initObsForm : Form d V := .truth true
  constraintForm : Form d V := .truth true
  actionConstraintForm : Form d V := .truth true
  actionObsForm : Form d V := .truth true

namespace PartialModel
variable {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (m : PartialModel d sizes V A)

def concrete : System (State V sizes A) where
  initial s := (evalActionP m.ops s s emptyEnv m.initForm).1 = true
  next s t := (evalActionP m.ops s t emptyEnv m.nextForm).1 = true
  safe s := evalFormP m.ops s s emptyEnv m.obsForm = some true

def initErr (s : State V sizes A) : Prop :=
  (evalActionP m.ops s s emptyEnv m.initForm).2 = true

def stepErr (s : State V sizes A) : Prop :=
  ∃ t, (evalActionP m.ops s t emptyEnv m.nextForm).2 = true

def obsErr (s : State V sizes A) : Prop :=
  evalFormP m.ops s s emptyEnv m.obsForm = none

def initObsErr (s : State V sizes A) : Prop :=
  evalFormP m.ops s s emptyEnv m.initObsForm = none

def constraintErr (s : State V sizes A) : Prop :=
  evalFormP m.ops s s emptyEnv m.constraintForm = none

def actionConstraintErr (s t : State V sizes A) : Prop :=
  evalFormP m.ops s t emptyEnv m.actionConstraintForm = none

def actionObsErr (s t : State V sizes A) : Prop :=
  evalFormP m.ops s t emptyEnv m.actionObsForm = none

def stateErr (s : State V sizes A) : Prop :=
  m.initErr s ∨ m.stepErr s ∨ m.obsErr s

private theorem formP_eq_rename (p : GroupPerm sizes) (s t : State V sizes A) (f : Form d V) (r : Option Bool) :
    (evalFormP m.ops (renameState p s) (renameState p t) emptyEnv f = r) ↔
      (evalFormP m.ops s t emptyEnv f = r) := by
  have h := evalFormP_equivariant p m.ops s t emptyEnv f; rw [renameEnv_empty] at h; rw [h]

private theorem actionP_eq_rename (p : GroupPerm sizes) (s t : State V sizes A) (f : Form d V) :
    evalActionP m.ops (renameState p s) (renameState p t) emptyEnv f =
      evalActionP m.ops s t emptyEnv f := by
  have h := evalActionP_equivariant p m.ops s t emptyEnv f; rwa [renameEnv_empty] at h

theorem init_rename (p : GroupPerm sizes) (s : State V sizes A) :
    m.concrete.initial (renameState p s) ↔ m.concrete.initial s := by
  dsimp only [concrete]; rw [m.actionP_eq_rename p s s m.initForm]

theorem next_rename (p : GroupPerm sizes) (s t : State V sizes A) :
    m.concrete.next (renameState p s) (renameState p t) ↔ m.concrete.next s t := by
  dsimp only [concrete]; rw [m.actionP_eq_rename p s t m.nextForm]

theorem safe_rename (p : GroupPerm sizes) (s : State V sizes A) :
    m.concrete.safe (renameState p s) ↔ m.concrete.safe s := m.formP_eq_rename p s s m.obsForm (some true)

theorem initErr_rename (p : GroupPerm sizes) (s : State V sizes A) :
    m.initErr (renameState p s) ↔ m.initErr s := by
  dsimp only [initErr]; rw [m.actionP_eq_rename p s s m.initForm]

theorem stepErr_rename (p : GroupPerm sizes) (s : State V sizes A) :
    m.stepErr (renameState p s) ↔ m.stepErr s := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨renameState p.inverse t, ?_⟩
    have hn := m.actionP_eq_rename p s (renameState p.inverse t) m.nextForm
    have hrt : renameState p (renameState p.inverse t) = t := by
      funext v; exact renameVal_right p (t v)
    rw [hrt] at hn
    exact (congrArg Prod.snd hn).symm.trans ht
  · rintro ⟨t, ht⟩
    refine ⟨renameState p t, ?_⟩
    exact (congrArg Prod.snd (m.actionP_eq_rename p s t m.nextForm)).trans ht

theorem obsErr_rename (p : GroupPerm sizes) (s : State V sizes A) :
    m.obsErr (renameState p s) ↔ m.obsErr s := m.formP_eq_rename p s s m.obsForm none

theorem initObsErr_rename (p : GroupPerm sizes) (s : State V sizes A) :
    m.initObsErr (renameState p s) ↔ m.initObsErr s := m.formP_eq_rename p s s m.initObsForm none

theorem constraintErr_rename (p : GroupPerm sizes) (s : State V sizes A) :
    m.constraintErr (renameState p s) ↔ m.constraintErr s := m.formP_eq_rename p s s m.constraintForm none

theorem actionConstraintErr_rename (p : GroupPerm sizes) (s t : State V sizes A) :
    m.actionConstraintErr (renameState p s) (renameState p t) ↔ m.actionConstraintErr s t :=
  m.formP_eq_rename p s t m.actionConstraintForm none

theorem actionObsErr_rename (p : GroupPerm sizes) (s t : State V sizes A) :
    m.actionObsErr (renameState p s) (renameState p t) ↔ m.actionObsErr s t :=
  m.formP_eq_rename p s t m.actionObsForm none

theorem stateErr_rename (p : GroupPerm sizes) (s : State V sizes A) :
    m.stateErr (renameState p s) ↔ m.stateErr s := by
  unfold stateErr
  exact or_congr (m.initErr_rename p s) (or_congr (m.stepErr_rename p s) (m.obsErr_rename p s))

def constrainedConcrete : ConstrainedSystem (State V sizes A) where
  toSystem := m.concrete
  initSafe s := evalFormP m.ops s s emptyEnv m.initObsForm = some true
  constraint s := evalFormP m.ops s s emptyEnv m.constraintForm = some true
  actionConstraint s t := evalFormP m.ops s t emptyEnv m.actionConstraintForm = some true
  actionSafe s t := evalFormP m.ops s t emptyEnv m.actionObsForm = some true

theorem initSafe_rename (p : GroupPerm sizes) (s : State V sizes A) :
    m.constrainedConcrete.initSafe (renameState p s) ↔ m.constrainedConcrete.initSafe s :=
  m.formP_eq_rename p s s m.initObsForm (some true)

theorem constraint_rename (p : GroupPerm sizes) (s : State V sizes A) :
    m.constrainedConcrete.constraint (renameState p s) ↔ m.constrainedConcrete.constraint s :=
  m.formP_eq_rename p s s m.constraintForm (some true)

theorem actionConstraint_rename (p : GroupPerm sizes) (s t : State V sizes A) :
    m.constrainedConcrete.actionConstraint (renameState p s) (renameState p t) ↔
      m.constrainedConcrete.actionConstraint s t :=
  m.formP_eq_rename p s t m.actionConstraintForm (some true)

theorem actionSafe_rename (p : GroupPerm sizes) (s t : State V sizes A) :
    m.constrainedConcrete.actionSafe (renameState p s) (renameState p t) ↔
      m.constrainedConcrete.actionSafe s t :=
  m.formP_eq_rename p s t m.actionObsForm (some true)

def orbitQuotient : OrbitQuotient sizes (State V sizes A) where
  subgroup := PermSubgroup.full sizes
  system := m.constrainedConcrete
  rename := renameState
  rename_identity := renameState_identity
  rename_then := renameState_then
  rename_inverse := renameState_inverse
  next_rename := fun p _ s t h => (m.next_rename p s t).mpr h
  safe_rename := fun p _ s => m.safe_rename p s
  initSafe_rename := fun p _ s => m.initSafe_rename p s
  constraint_rename := fun p _ s => m.constraint_rename p s
  actionConstraint_rename := fun p _ s t => m.actionConstraint_rename p s t
  actionSafe_rename := fun p _ s t => m.actionSafe_rename p s t

def reduced : System (Quotient m.orbitQuotient.setoid) :=
  m.orbitQuotient.reduced

def constrainedReduced : ConstrainedSystem (Quotient m.orbitQuotient.setoid) :=
  m.orbitQuotient.constrainedReduced

theorem certificate : Certificate m.concrete m.reduced m.orbitQuotient.symProject :=
  m.orbitQuotient.symmetry_certificate

theorem optimization_correct :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ a, Reachable m.reduced a → m.reduced.safe a) :=
  m.orbitQuotient.optimization_correct

theorem specification_correct :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ a, Reachable (withStuttering m.reduced) a → m.reduced.safe a) :=
  m.orbitQuotient.specification_correct

theorem counterexample_lifts {a} (ha : Reachable m.reduced a) (bad : ¬ m.reduced.safe a) :
    ∃ s, Reachable m.concrete s ∧ m.orbitQuotient.symProject s = a ∧ ¬ m.concrete.safe s :=
  m.orbitQuotient.counterexample_lifts ha bad

theorem deadlock_preserved (s : State V sizes A) :
    (¬ ∃ t, m.concrete.next s t) ↔ (¬ ∃ a, m.reduced.next (m.orbitQuotient.symProject s) a) :=
  m.orbitQuotient.deadlock_preserved s

theorem constrained_certificate :
    ConstrainedCertificate m.constrainedConcrete m.constrainedReduced m.orbitQuotient.symProject :=
  m.orbitQuotient.symmetry_constrained_certificate

def reducedInitErr (a : Quotient m.orbitQuotient.setoid) : Prop :=
  Quotient.liftOn a m.initErr (by
    rintro s t ⟨p, _, rfl⟩
    exact propext (m.initErr_rename p s).symm)

def reducedErr (a : Quotient m.orbitQuotient.setoid) : Prop :=
  Quotient.liftOn a m.stateErr (by
    rintro s t ⟨p, _, rfl⟩
    exact propext (m.stateErr_rename p s).symm)

theorem init_error_preserved :
    (∃ s, m.initErr s) ↔ (∃ a, m.reducedInitErr a) := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨m.orbitQuotient.symProject s, hs⟩
  · rintro ⟨a, ha⟩
    refine Quotient.inductionOn a (fun s hs => ⟨s, hs⟩) ha

theorem error_preserved (s : State V sizes A) :
    m.stateErr s ↔ m.reducedErr (m.orbitQuotient.symProject s) := Iff.rfl

theorem error_reachable_preserved :
    (∃ s, Reachable m.concrete s ∧ m.stateErr s) ↔
    (∃ a, Reachable m.reduced a ∧ m.reducedErr a) :=
  ⟨fun ⟨s, hs, herr⟩ => ⟨m.orbitQuotient.symProject s, reachable_forward m.certificate hs, herr⟩,
   fun ⟨_, ha, herr⟩ =>
     let ⟨s, hs, hs_eq⟩ := reachable_backward m.certificate ha
     ⟨s, hs, (m.error_preserved s).mpr (hs_eq ▸ herr)⟩⟩

/-- Errors evaluated on every generated initial state: invariant, implied-init
    property, and state constraint (even if `¬ constraint s`). -/
def initCheckErr (s : State V sizes A) : Prop :=
  m.obsErr s ∨ m.initObsErr s ∨ m.constraintErr s

/-- Errors evaluated while expanding an admitted reachable state `s`:
    `Next` enumeration errors, or on any generated `next` successor `t`:
    invariant, action property, state constraint, or (when `constraint t` holds,
    matching `tlx-runtime::admits`) action constraint errors. -/
def constrainedStepErr (s : State V sizes A) : Prop :=
  m.stepErr s ∨
    ∃ t, m.concrete.next s t ∧
      (m.obsErr t ∨ m.actionObsErr s t ∨ m.constraintErr t ∨
        (m.constrainedConcrete.constraint t ∧ m.actionConstraintErr s t))

theorem initCheckErr_rename (p : GroupPerm sizes) (s : State V sizes A) :
    m.initCheckErr (renameState p s) ↔ m.initCheckErr s := by
  unfold initCheckErr
  exact or_congr (m.obsErr_rename p s) (or_congr (m.initObsErr_rename p s) (m.constraintErr_rename p s))

theorem constrainedStepErr_rename (p : GroupPerm sizes) (s : State V sizes A) :
    m.constrainedStepErr (renameState p s) ↔ m.constrainedStepErr s := by
  unfold constrainedStepErr
  refine or_congr (m.stepErr_rename p s) ?_
  constructor
  · rintro ⟨t, hn, herr⟩
    let u := renameState p.inverse t
    have hrt : renameState p u = t := by funext v; exact renameVal_right p (t v)
    refine ⟨u, ?_, ?_⟩
    · rw [← hrt] at hn
      exact (m.next_rename p s u).mp hn
    · rw [← hrt] at herr
      rcases herr with ho | hao | hc | ⟨hct, hac⟩
      · exact Or.inl ((m.obsErr_rename p u).mp ho)
      · exact Or.inr (Or.inl ((m.actionObsErr_rename p s u).mp hao))
      · exact Or.inr (Or.inr (Or.inl ((m.constraintErr_rename p u).mp hc)))
      · exact Or.inr (Or.inr (Or.inr ⟨(m.constraint_rename p u).mp hct, (m.actionConstraintErr_rename p s u).mp hac⟩))
  · rintro ⟨t, hn, herr⟩
    refine ⟨renameState p t, (m.next_rename p s t).mpr hn, ?_⟩
    rcases herr with ho | hao | hc | ⟨hct, hac⟩
    · exact Or.inl ((m.obsErr_rename p t).mpr ho)
    · exact Or.inr (Or.inl ((m.actionObsErr_rename p s t).mpr hao))
    · exact Or.inr (Or.inr (Or.inl ((m.constraintErr_rename p t).mpr hc)))
    · exact Or.inr (Or.inr (Or.inr ⟨(m.constraint_rename p t).mpr hct, (m.actionConstraintErr_rename p s t).mpr hac⟩))

def reducedInitCheckErr (a : Quotient m.orbitQuotient.setoid) : Prop :=
  Quotient.liftOn a m.initCheckErr (by
    rintro s t ⟨p, _, rfl⟩
    exact propext (m.initCheckErr_rename p s).symm)

def reducedConstrainedStepErr (a : Quotient m.orbitQuotient.setoid) : Prop :=
  Quotient.liftOn a m.constrainedStepErr (by
    rintro s t ⟨p, _, rfl⟩
    exact propext (m.constrainedStepErr_rename p s).symm)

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
      exact ⟨m.orbitQuotient.symProject s, (m.certificate.initial _).mpr ⟨s, hi, rfl⟩, herr⟩
    · rintro ⟨a, ha, herr⟩
      obtain ⟨s, hi, hs_eq⟩ := (m.certificate.initial a).mp ha
      rw [← hs_eq] at herr
      exact ⟨s, hi, herr⟩
  · constructor
    · rintro ⟨s, hs, herr⟩
      exact ⟨m.orbitQuotient.symProject s, admitted_reachable_forward m.constrained_certificate hs, herr⟩
    · rintro ⟨a, ha, herr⟩
      obtain ⟨s, hs, hs_eq⟩ := admitted_reachable_backward m.constrained_certificate ha
      rw [← hs_eq] at herr
      exact ⟨s, hs, herr⟩

end PartialModel

end
end TlxOptimization.EquivRule

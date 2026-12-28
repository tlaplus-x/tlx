/- Connected temporal erasure certificate (`ErasedTemporalRule`) over
`Rules.lean`, `ErasureCertificate.lean`, and `TemporalLogic.lean`.

Covers erasing unobserved variables (including intra-step primed-scratch
variables `v' = rhs(C, C')`) and unobserved fields of fixed-schema records
under temporal specifications (`PROPERTY` / `WF_sub(A)` / `SF_sub(A)`),
proving:
- all safety, constrained-safety, deadlock, and equivariance theorems by
  delegating to `ErasureRule.Model`,
- kernel-checked TLA+ subscript soundness (`fairSubPreserved`): whenever a
  fairness subscript `sub` mentions erased coordinates, no hidden-writing
  branch can satisfy `fairAction k c d` without also changing retained `sub_C`,
- exact equivalence of concrete and reduced fairness taken/enabled predicates,
- forward projection (`trace_projects`) and backward lifting
  (`reduced_trace_lifts`) of stuttering-closed admitted fair traces,
- full LTL verdict equivalence (`temporal_optimization_correct`), and
- concrete lasso closure in at most 2 cycle unrollings (`reduced_lasso_lifts`)
  via coordinatewise overwrite-or-identity idempotence (`F (F h) = F h`),
  holding even over infinite hidden value domains `V`. -/
set_option autoImplicit false
namespace TlxOptimization.ErasedTemporalRule
open TlxOptimization ErasureRule
noncomputable section

/-- A single-coordinate map `V → V` is memoryless overwrite-or-identity if it
either leaves every value unchanged (`UNCHANGED`) or overwrites it with a
constant independent of the previous hidden value (`v' = rhs(C, C')`). -/
def IsOverwriteOrId {V : Type} (f : V → V) : Prop :=
  (∀ x, f x = x) ∨ (∃ v, ∀ x, f x = v)

theorem isOverwriteOrId_id {V : Type} : IsOverwriteOrId (fun x : V => x) :=
  Or.inl fun _ => rfl

theorem isOverwriteOrId_const {V : Type} (v : V) : IsOverwriteOrId (fun _ : V => v) :=
  Or.inr ⟨v, fun _ => rfl⟩

theorem isOverwriteOrId_comp {V : Type} {f g : V → V}
    (hf : IsOverwriteOrId f) (hg : IsOverwriteOrId g) :
    IsOverwriteOrId (fun x => g (f x)) := by
  rcases hg with hgid | ⟨v, hv⟩
  · rcases hf with hfid | ⟨u, hu⟩
    · exact Or.inl fun x => by dsimp only; rw [hgid, hfid]
    · exact Or.inr ⟨u, fun x => by dsimp only; rw [hgid, hu]⟩
  · exact Or.inr ⟨v, fun x => hv (f x)⟩

theorem isOverwriteOrId_idempotent {V : Type} {f : V → V}
    (hf : IsOverwriteOrId f) (x : V) : f (f x) = f x := by
  rcases hf with hid | ⟨v, hv⟩
  · rw [hid]
  · rw [hv, hv]

/-- Memoryless overwrite-or-frame erasure model with temporal state/action
atoms and individual `WF`/`SF` fairness obligations. -/
structure Model (C V W : Type) (HiddenCount BranchCount : Nat) where
  initial : C → W → Prop
  seed : C → W → (Fin HiddenCount → V)
  branchStep : Fin BranchCount → C → C → W → Prop
  slotUpdate : Fin HiddenCount → Fin BranchCount → C → C → W → Option V
  branchWritesHidden : Fin BranchCount → Bool
  hiddenWritesConsistent :
    ∀ (i : Fin HiddenCount) (b : Fin BranchCount) (c d : C) (w : W),
      branchWritesHidden b = false → slotUpdate i b c d w = none
  observe : C → Prop
  initObserve : C → Prop := fun _ => True
  constraint : C → Prop := fun _ => True
  actionConstraint : C → C → Prop := fun _ _ => True
  actionObserve : C → C → Prop := fun _ _ => True
  stateAtomCount : Nat
  actionAtomCount : Nat
  fairCount : Nat
  stateAtom : Fin stateAtomCount → C → Prop
  actionAtom : Fin actionAtomCount → C → C → Prop
  fairStrong : Fin fairCount → Bool
  fairAction : Fin fairCount → C → C → Prop
  fairSub : Fin fairCount → C → C → Prop
  fairSubMentionsHidden : Fin fairCount → Bool
  fairEnabledIsGraph : Fin fairCount → Bool := fun _ => true
  fairRawEnabled : Fin fairCount → C → Prop := fun _ _ => True
  fairSubPreserved :
    ∀ (k : Fin fairCount) (b : Fin BranchCount) (c d : C) (w : W),
      fairSubMentionsHidden k = true →
      branchStep b c d w →
      fairAction k c d →
      ¬ fairSub k c d →
      branchWritesHidden b = false

namespace Model
variable {C V W : Type} {HiddenCount BranchCount : Nat}
  (m : Model C V W HiddenCount BranchCount)

def applyBranch (b : Fin BranchCount) (c d : C) (w : W)
    (h : Fin HiddenCount → V) : Fin HiddenCount → V :=
  fun i => match m.slotUpdate i b c d w with
    | none => h i
    | some v => v

theorem applyBranch_eq_self_of_no_write {b : Fin BranchCount} {c d : C} {w : W}
    (hb : m.branchWritesHidden b = false) (h : Fin HiddenCount → V) :
    m.applyBranch b c d w h = h := by
  funext i
  dsimp only [applyBranch]
  rw [m.hiddenWritesConsistent i b c d w hb]

theorem applyBranch_coord_overwriteOrId (b : Fin BranchCount) (c d : C) (w : W)
    (i : Fin HiddenCount) :
    IsOverwriteOrId (fun x => match m.slotUpdate i b c d w with | none => x | some v => v) := by
  cases h : m.slotUpdate i b c d w with
  | none => exact isOverwriteOrId_id
  | some v => exact isOverwriteOrId_const v

def toErasureModel : ErasureRule.Model C (Fin HiddenCount → V) (Fin BranchCount × W) where
  initial c choice := m.initial c choice.2
  seed c choice := m.seed c choice.2
  step c d choice := m.branchStep choice.1 c d choice.2
  update c d choice h := m.applyBranch choice.1 c d choice.2 h
  observe := m.observe
  initObserve := m.initObserve
  constraint := m.constraint
  actionConstraint := m.actionConstraint
  actionObserve := m.actionObserve

def concrete : System (C × (Fin HiddenCount → V)) := m.toErasureModel.concrete
def reduced : System C := m.toErasureModel.reduced
def project (_m : Model C V W HiddenCount BranchCount) (s : C × (Fin HiddenCount → V)) : C := s.1
def constrainedConcrete : ConstrainedSystem (C × (Fin HiddenCount → V)) := m.toErasureModel.constrainedConcrete
def constrainedReduced : ConstrainedSystem C := m.toErasureModel.constrainedReduced

theorem certificate : Certificate m.concrete m.reduced m.project :=
  m.toErasureModel.certificate

theorem optimization_correct :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ a, Reachable m.reduced a → m.reduced.safe a) :=
  m.toErasureModel.optimization_correct

theorem specification_correct :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ a, Reachable (withStuttering m.reduced) a → m.reduced.safe a) :=
  m.toErasureModel.specification_correct

theorem counterexample_lifts {a} (ha : Reachable m.reduced a) (bad : ¬ m.reduced.safe a) :
    ∃ s, Reachable m.concrete s ∧ m.project s = a ∧ ¬ m.concrete.safe s :=
  m.toErasureModel.counterexample_lifts ha bad

theorem deadlock_preserved (s : C × (Fin HiddenCount → V)) :
    (¬ ∃ t, m.concrete.next s t) ↔ (¬ ∃ a, m.reduced.next (m.project s) a) :=
  m.toErasureModel.deadlock_preserved s

theorem constrained_certificate :
    ConstrainedCertificate m.constrainedConcrete m.constrainedReduced m.project :=
  m.toErasureModel.constrained_certificate

/-! ### Admitted Temporal Traces & Subscript Soundness -/

def admittedInitConcrete (s : C × (Fin HiddenCount → V)) : Prop :=
  m.concrete.initial s ∧ m.constraint s.1

def admittedStepConcrete (s t : C × (Fin HiddenCount → V)) : Prop :=
  m.concrete.next s t ∧ m.constraint t.1 ∧ m.actionConstraint s.1 t.1

def admittedOrStutterConcrete (s t : C × (Fin HiddenCount → V)) : Prop :=
  m.admittedStepConcrete s t ∨ s = t

def rawOrStutterConcrete (s t : C × (Fin HiddenCount → V)) : Prop :=
  m.concrete.next s t ∨ s = t

theorem admittedOrStutterConcrete_imp_raw {s t : C × (Fin HiddenCount → V)}
    (h : m.admittedOrStutterConcrete s t) : m.rawOrStutterConcrete s t :=
  h.elim (fun ha => Or.inl ha.1) Or.inr

def admittedInitReduced (c : C) : Prop :=
  m.reduced.initial c ∧ m.constraint c

def admittedStepReduced (c d : C) : Prop :=
  m.reduced.next c d ∧ m.constraint d ∧ m.actionConstraint c d

def admittedOrStutterReduced (c d : C) : Prop :=
  m.admittedStepReduced c d ∨ c = d

def rawOrStutterReduced (c d : C) : Prop :=
  m.reduced.next c d ∨ c = d

/-- Concrete fairness taken predicate: `fairAction k s.1 t.1` together with
subscript change, including hidden-coordinate change whenever
`fairSubMentionsHidden k = true`. -/
def concreteFairTaken (k : Fin m.fairCount) (s t : C × (Fin HiddenCount → V)) : Prop :=
  m.fairAction k s.1 t.1 ∧
    (m.fairSub k s.1 t.1 ∨ (m.fairSubMentionsHidden k = true ∧ t.2 ≠ s.2))

def reducedFairTaken (k : Fin m.fairCount) (c d : C) : Prop :=
  m.fairAction k c d ∧ m.fairSub k c d

theorem fairTaken_iff_of_step {k : Fin m.fairCount} {s t : C × (Fin HiddenCount → V)}
    (hstep : m.rawOrStutterConcrete s t) :
    m.concreteFairTaken k s t ↔ m.reducedFairTaken k s.1 t.1 := by
  constructor
  · rintro ⟨hact, hsub | ⟨hmh, hne⟩⟩
    · exact ⟨hact, hsub⟩
    · refine ⟨hact, Classical.byContradiction fun hnsub => ?_⟩
      rcases hstep with ⟨⟨b, w⟩, hbr, hupd⟩ | heq
      · have hnowrite := m.fairSubPreserved k b s.1 t.1 w hmh hbr hact hnsub
        have hkeep := m.applyBranch_eq_self_of_no_write (c := s.1) (d := t.1) (w := w) hnowrite s.2
        exact hne (hupd.trans hkeep)
      · exact hne (congrArg Prod.snd heq.symm)
  · rintro ⟨hact, hsub⟩
    exact ⟨hact, Or.inl hsub⟩

/-- Graph-step fairness enabledness quantifies over raw `Next` successors and
stuttering (including `CONSTRAINT`/`ACTION_CONSTRAINT`-rejected successors),
matching TLC and `tlx-eval`'s `StateAtom::EnabledVia` while traces still
restrict steps to `admittedOrStutterConcrete` / `admittedOrStutterReduced`. -/
def concreteFairEnabled (k : Fin m.fairCount) (s : C × (Fin HiddenCount → V)) : Prop :=
  if m.fairEnabledIsGraph k then
    ∃ t, m.rawOrStutterConcrete s t ∧ m.concreteFairTaken k s t
  else
    m.fairRawEnabled k s.1

def reducedFairEnabled (k : Fin m.fairCount) (c : C) : Prop :=
  if m.fairEnabledIsGraph k then
    ∃ d, m.rawOrStutterReduced c d ∧ m.reducedFairTaken k c d
  else
    m.fairRawEnabled k c

theorem fairEnabled_iff (k : Fin m.fairCount) (s : C × (Fin HiddenCount → V)) :
    m.concreteFairEnabled k s ↔ m.reducedFairEnabled k s.1 := by
  unfold concreteFairEnabled reducedFairEnabled
  cases h : m.fairEnabledIsGraph k
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    constructor
    · rintro ⟨t, hst, htk⟩
      refine ⟨t.1, ?_, (m.fairTaken_iff_of_step hst).mp htk⟩
      rcases hst with ⟨choice, hbr, _⟩ | heq
      · exact Or.inl ⟨choice, hbr⟩
      · exact Or.inr (congrArg Prod.fst heq)
    · rintro ⟨d, hcd, htk⟩
      rcases hcd with ⟨choice, hbr⟩ | heq
      · let t : C × (Fin HiddenCount → V) := (d, m.applyBranch choice.1 s.1 d choice.2 s.2)
        have hst : m.rawOrStutterConcrete s t :=
          Or.inl ⟨choice, hbr, rfl⟩
        exact ⟨t, hst, (m.fairTaken_iff_of_step hst).mpr htk⟩
      · subst heq
        exact ⟨s, Or.inr rfl, (m.fairTaken_iff_of_step (Or.inr rfl)).mpr htk⟩

def ConcreteFairTrace (σ : Nat → C × (Fin HiddenCount → V)) : Prop :=
  m.admittedInitConcrete (σ 0) ∧
  (∀ n, m.admittedOrStutterConcrete (σ n) (σ (n + 1))) ∧
  ∀ k : Fin m.fairCount,
    satisfiesFair (m.fairStrong k)
      (fun n => m.concreteFairEnabled k (σ n))
      (fun n => m.concreteFairTaken k (σ n) (σ (n + 1)))

def ReducedFairTrace (τ : Nat → C) : Prop :=
  m.admittedInitReduced (τ 0) ∧
  (∀ n, m.admittedOrStutterReduced (τ n) (τ (n + 1))) ∧
  ∀ k : Fin m.fairCount,
    satisfiesFair (m.fairStrong k)
      (fun n => m.reducedFairEnabled k (τ n))
      (fun n => m.reducedFairTaken k (τ n) (τ (n + 1)))

def evalConcreteLtl (φ : LtlFormula m.stateAtomCount m.actionAtomCount)
    (σ : Nat → C × (Fin HiddenCount → V)) (n : Nat) : Prop :=
  evalLtlAt (fun i k => m.stateAtom i (σ k).1) (fun j k => m.actionAtom j (σ k).1 (σ (k + 1)).1) φ n

def evalReducedLtl (φ : LtlFormula m.stateAtomCount m.actionAtomCount)
    (τ : Nat → C) (n : Nat) : Prop :=
  evalLtlAt (fun i k => m.stateAtom i (τ k)) (fun j k => m.actionAtom j (τ k) (τ (k + 1))) φ n

theorem trace_projects (σ : Nat → C × (Fin HiddenCount → V)) (hσ : m.ConcreteFairTrace σ) :
    let τ : Nat → C := fun n => m.project (σ n)
    m.ReducedFairTrace τ ∧
      ∀ φ n, m.evalConcreteLtl φ σ n ↔ m.evalReducedLtl φ τ n := by
  rcases hσ with ⟨⟨⟨choice0, hinit0, _⟩, hc0⟩, hstep, hfair⟩
  refine ⟨⟨⟨⟨choice0, hinit0⟩, hc0⟩, ?_, ?_⟩, fun φ n => Iff.rfl⟩
  · intro n
    rcases hstep n with ⟨⟨choice, hbr, _⟩, hc, hac⟩ | heq
    · exact Or.inl ⟨⟨choice, hbr⟩, hc, hac⟩
    · exact Or.inr (congrArg Prod.fst heq)
  · intro k
    exact (satisfiesFair_iff_of_equiv
      (fun n => m.fairEnabled_iff k (σ n))
      (fun n => m.fairTaken_iff_of_step (m.admittedOrStutterConcrete_imp_raw (hstep n)))).mp (hfair k)

private def liftHiddenStep (c d : C) (h : Fin HiddenCount → V) : Fin HiddenCount → V :=
  @dite _ (m.admittedStepReduced c d) (Classical.propDecidable _)
    (fun hstep =>
      let choice := Classical.choose hstep.1
      m.applyBranch choice.1 c d choice.2 h)
    (fun _ => h)

private theorem liftHiddenStep_sound (c d : C) (hcd : m.admittedOrStutterReduced c d)
    (h : Fin HiddenCount → V) :
    m.admittedOrStutterConcrete (c, h) (d, m.liftHiddenStep c d h) := by
  unfold liftHiddenStep
  by_cases hstep : m.admittedStepReduced c d
  · simp only [hstep, ↓reduceDIte]
    exact Or.inl ⟨⟨Classical.choose hstep.1, Classical.choose_spec hstep.1, rfl⟩, hstep.2.1, hstep.2.2⟩
  · simp only [hstep, ↓reduceDIte]
    rcases hcd with h' | heq
    · exact absurd h' hstep
    · subst heq; exact Or.inr rfl

private theorem liftHiddenStep_coord_overwriteOrId (c d : C) (i : Fin HiddenCount) :
    ∃ f : V → V, IsOverwriteOrId f ∧ ∀ h, m.liftHiddenStep c d h i = f (h i) := by
  unfold liftHiddenStep
  by_cases hstep : m.admittedStepReduced c d
  · simp only [hstep, ↓reduceDIte]
    let choice := Classical.choose hstep.1
    exact ⟨_, m.applyBranch_coord_overwriteOrId choice.1 c d choice.2 i, fun _ => rfl⟩
  · simp only [hstep, ↓reduceDIte]
    exact ⟨id, isOverwriteOrId_id, fun _ => rfl⟩

private def liftTraceOf (τ : Nat → C) (hinit : m.reduced.initial (τ 0)) :
    Nat → C × (Fin HiddenCount → V)
  | 0 => (τ 0, m.seed (τ 0) (Classical.choose hinit).2)
  | n + 1 => (τ (n + 1), m.liftHiddenStep (τ n) (τ (n + 1)) (liftTraceOf τ hinit n).2)

private theorem liftTraceOf_fst (τ : Nat → C) (hinit : m.reduced.initial (τ 0)) :
    ∀ n, (m.liftTraceOf τ hinit n).1 = τ n
  | 0 => rfl
  | _ + 1 => rfl

private theorem liftTraceOf_step (τ : Nat → C) (hinit : m.reduced.initial (τ 0))
    (hstep : ∀ n, m.admittedOrStutterReduced (τ n) (τ (n + 1))) (n : Nat) :
    m.admittedOrStutterConcrete (m.liftTraceOf τ hinit n) (m.liftTraceOf τ hinit (n + 1)) := by
  have hfst := m.liftTraceOf_fst τ hinit n
  cases hσ : m.liftTraceOf τ hinit n with
  | mk c h =>
    have hc : c = τ n := by rw [← hfst, hσ]
    subst hc
    dsimp only [liftTraceOf]
    rw [hσ]
    exact m.liftHiddenStep_sound (τ n) (τ (n + 1)) (hstep n) h

theorem reduced_trace_lifts (τ : Nat → C) (hτ : m.ReducedFairTrace τ) :
    ∃ σ : Nat → C × (Fin HiddenCount → V),
      m.ConcreteFairTrace σ ∧
      (∀ n, m.project (σ n) = τ n) ∧
      (∀ φ n, m.evalConcreteLtl φ σ n ↔ m.evalReducedLtl φ τ n) := by
  rcases hτ with ⟨⟨hinit, hc0⟩, hstep, hfair⟩
  let σ := m.liftTraceOf τ hinit
  have hproj : ∀ n, (σ n).1 = τ n := m.liftTraceOf_fst τ hinit
  have hst : ∀ n, m.admittedOrStutterConcrete (σ n) (σ (n + 1)) := m.liftTraceOf_step τ hinit hstep
  refine ⟨σ, ⟨⟨⟨Classical.choose hinit, Classical.choose_spec hinit, rfl⟩, hc0⟩, hst, ?_⟩, hproj, ?_⟩
  · intro k
    exact (satisfiesFair_iff_of_equiv
      (fun n => by rw [m.fairEnabled_iff k (σ n), hproj n])
      (fun n => by rw [m.fairTaken_iff_of_step (m.admittedOrStutterConcrete_imp_raw (hst n)), hproj n, hproj (n + 1)])).mpr (hfair k)
  · intro φ n
    exact evalLtlAt_iff_of_equiv
      (fun i k => by rw [hproj k])
      (fun j k => by rw [hproj k, hproj (k + 1)]) φ n

theorem temporal_optimization_correct (φ : LtlFormula m.stateAtomCount m.actionAtomCount) :
    (∀ σ, m.ConcreteFairTrace σ → m.evalConcreteLtl φ σ 0) ↔
    (∀ τ, m.ReducedFairTrace τ → m.evalReducedLtl φ τ 0) := by
  constructor
  · intro hconc τ hτ
    obtain ⟨σ, hσ, _, heval⟩ := m.reduced_trace_lifts τ hτ
    exact (heval φ 0).mp (hconc σ hσ)
  · intro hred σ hσ
    obtain ⟨hτ, heval⟩ := m.trace_projects σ hσ
    exact (heval φ 0).mpr (hred _ hτ)

/-! ### Bounded 2-Unrolling Concrete Lasso Closure -/

/-- A periodic lasso in the reduced state space `C`. -/
structure ReducedLasso (m : Model C V W HiddenCount BranchCount) where
  pref : List C
  cyc : List C
  cyc_ne : cyc ≠ []

namespace ReducedLasso
variable {m : Model C V W HiddenCount BranchCount} (lasso : ReducedLasso m)

theorem cycLenPos : 0 < lasso.cyc.length :=
  Nat.pos_of_ne_zero (fun h => lasso.cyc_ne (List.eq_nil_of_length_eq_zero h))

def trace (n : Nat) : C :=
  if h : n < lasso.pref.length then
    lasso.pref[n]
  else
    lasso.cyc[(n - lasso.pref.length) % lasso.cyc.length]'(Nat.mod_lt _ lasso.cycLenPos)

theorem trace_periodic (n : Nat) (h : lasso.pref.length ≤ n) :
    lasso.trace (n + lasso.cyc.length) = lasso.trace n := by
  unfold trace
  have h1 : ¬ (n + lasso.cyc.length < lasso.pref.length) := by omega
  have h2 : ¬ (n < lasso.pref.length) := by omega
  simp only [h1, h2, ↓reduceDIte]
  have hsub : n + lasso.cyc.length - lasso.pref.length = (n - lasso.pref.length) + lasso.cyc.length := by omega
  simp only [hsub, Nat.add_mod_right]

end ReducedLasso

/-- Applying `L` consecutive cycle steps starting at any cycle boundary `base`
acts coordinatewise via a fixed overwrite-or-identity map `F i`. -/
private theorem liftTraceOf_periodic_cycle
    (τ : Nat → C) (P L : Nat)
    (hper : ∀ n, P ≤ n → τ (n + L) = τ n)
    (hinit : m.reduced.initial (τ 0)) :
    ∃ F : Fin HiddenCount → V → V,
      (∀ i, IsOverwriteOrId (F i)) ∧
      ∀ base, P ≤ base → (base - P) % L = 0 →
        ∀ i, (m.liftTraceOf τ hinit (base + L)).2 i = F i ((m.liftTraceOf τ hinit base).2 i) := by
  suffices hrec : ∀ k, k ≤ L →
      ∃ F : Fin HiddenCount → V → V,
        (∀ i, IsOverwriteOrId (F i)) ∧
        ∀ base, P ≤ base → (base - P) % L = 0 →
          ∀ i, (m.liftTraceOf τ hinit (base + k)).2 i =
               F i ((m.liftTraceOf τ hinit base).2 i) from hrec L (Nat.le_refl L)
  intro k hk
  induction k with
  | zero =>
    exact ⟨fun _ x => x, fun _ => isOverwriteOrId_id, fun base _ _ i => rfl⟩
  | succ k ih =>
    obtain ⟨Fk, hFk, hEqk⟩ := ih (Nat.le_of_succ_le hk)
    have hcoord : ∀ i, ∃ g : V → V, IsOverwriteOrId g ∧
        ∀ h, m.liftHiddenStep (τ (P + k)) (τ (P + k + 1)) h i = g (h i) :=
      fun i => m.liftHiddenStep_coord_overwriteOrId (τ (P + k)) (τ (P + k + 1)) i
    let g : Fin HiddenCount → V → V := fun i => Classical.choose (hcoord i)
    have hg_ow : ∀ i, IsOverwriteOrId (g i) := fun i => (Classical.choose_spec (hcoord i)).1
    have hg_eq : ∀ i h, m.liftHiddenStep (τ (P + k)) (τ (P + k + 1)) h i = g i (h i) :=
      fun i => (Classical.choose_spec (hcoord i)).2
    refine ⟨fun i x => g i (Fk i x), fun i => isOverwriteOrId_comp (hFk i) (hg_ow i), ?_⟩
    intro base hP hmod i
    have hper_mul : ∀ q m, P ≤ m → τ (m + q * L) = τ m := by
      intro q
      induction q with
      | zero => intro m _; simp
      | succ q ihq =>
        intro m hm
        have h1 : m + (q + 1) * L = (m + q * L) + L := by rw [Nat.succ_mul, Nat.add_assoc]
        rw [h1, hper (m + q * L) (by omega), ihq m hm]
    have hbase_eq : base = P + ((base - P) / L) * L := by
      have hdiv := Nat.div_add_mod (base - P) L
      rw [hmod, Nat.add_zero, Nat.mul_comm] at hdiv
      omega
    have hτ0 : τ (base + k) = τ (P + k) := by
      have h1 : base + k = (P + k) + ((base - P) / L) * L := by omega
      rw [h1]
      exact hper_mul ((base - P) / L) (P + k) (by omega)
    have hτ1 : τ (base + k + 1) = τ (P + k + 1) := by
      have h1 : base + k + 1 = (P + k + 1) + ((base - P) / L) * L := by omega
      rw [h1]
      exact hper_mul ((base - P) / L) (P + k + 1) (by omega)
    change m.liftHiddenStep (τ (base + k)) (τ (base + k + 1))
      (m.liftTraceOf τ hinit (base + k)).2 i = g i (Fk i ((m.liftTraceOf τ hinit base).2 i))
    rw [hτ0, hτ1, hg_eq i, hEqk base hP hmod i]

/-- Every fair reduced lasso `(pref, cyc)` lifts to a genuine concrete fair
lasso closing after at most 2 cycle traversals (`prefixLen = pref.length + cyc.length`,
`cycleLen = cyc.length`), preserving all LTL truth values even for infinite `V`. -/
theorem reduced_lasso_lifts
    (lasso : ReducedLasso m)
    (hfair : m.ReducedFairTrace lasso.trace) :
    ∃ cl : ConcreteLasso (C × (Fin HiddenCount → V)),
      cl.prefixLen = lasso.pref.length + lasso.cyc.length ∧
      cl.cycleLen = lasso.cyc.length ∧
      m.ConcreteFairTrace cl.trace ∧
      (∀ n, m.project (cl.trace n) = lasso.trace n) ∧
      (∀ φ, m.evalConcreteLtl φ cl.trace 0 ↔ m.evalReducedLtl φ lasso.trace 0) := by
  rcases hfair with ⟨⟨hinit, hc0⟩, hstep, hfair_cond⟩
  let P := lasso.pref.length
  let L := lasso.cyc.length
  have hL : 0 < L := lasso.cycLenPos
  let σ := m.liftTraceOf lasso.trace hinit
  have hproj : ∀ n, (σ n).1 = lasso.trace n := m.liftTraceOf_fst lasso.trace hinit
  have hst : ∀ n, m.admittedOrStutterConcrete (σ n) (σ (n + 1)) := m.liftTraceOf_step lasso.trace hinit hstep
  obtain ⟨F, hF_ow, hF_eq⟩ := m.liftTraceOf_periodic_cycle lasso.trace P L lasso.trace_periodic hinit
  have hclose : σ (P + L + L) = σ (P + L) := by
    apply Prod.ext
    · rw [hproj (P + L + L), hproj (P + L)]
      exact lasso.trace_periodic (P + L) (by omega)
    · funext i
      have h1 := hF_eq P (Nat.le_refl P) (by simp) i
      have h2 := hF_eq (P + L) (by omega) (by rw [Nat.add_sub_cancel_left, Nat.mod_self]) i
      rw [h2, h1]
      exact isOverwriteOrId_idempotent (hF_ow i) ((σ P).2 i)
  let P' := P + L
  let cl : ConcreteLasso (C × (Fin HiddenCount → V)) := {
    trace := foldPeriodic σ P' L
    prefixLen := P'
    cycleLen := L
    cycleLen_pos := hL
    periodic := foldPeriodic_periodic σ P' L
  }
  have hproj_cl : ∀ n, (cl.trace n).1 = lasso.trace n := by
    intro n
    dsimp only [cl]
    by_cases hlt : n < P'
    · rw [foldPeriodic_lt σ hlt, hproj n]
    · have hge : P' ≤ n := by omega
      rw [foldPeriodic_ge σ hge, hproj]
      have h1 : ¬ (P' + (n - P') % L < lasso.pref.length) := by omega
      have h2 : ¬ (n < lasso.pref.length) := by omega
      unfold ReducedLasso.trace
      simp only [h1, h2, ↓reduceDIte]
      have hmod : (P' + (n - P') % L - lasso.pref.length) % lasso.cyc.length =
          (n - lasso.pref.length) % lasso.cyc.length := by
        have ha : P' + (n - P') % L - lasso.pref.length = (n - P') % L + L := by omega
        have hb : n - lasso.pref.length = (n - P') + L := by omega
        change (P' + (n - P') % L - lasso.pref.length) % L = (n - lasso.pref.length) % L
        rw [ha, hb, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_mod]
      simp only [hmod]
  have hstep_cl : ∀ n, m.admittedOrStutterConcrete (cl.trace n) (cl.trace (n + 1)) := by
    intro n
    dsimp only [cl]
    by_cases h1 : n + 1 < P'
    · rw [foldPeriodic_lt σ (by omega), foldPeriodic_lt σ h1]
      exact hst n
    · by_cases h2 : n + 1 = P'
      · rw [foldPeriodic_lt σ (by omega), foldPeriodic_ge σ (by omega)]
        have hzero : (n + 1 - P') % L = 0 := by rw [h2, Nat.sub_self, Nat.zero_mod]
        rw [hzero, Nat.add_zero, ← h2]
        exact hst n
      · have hge : P' ≤ n := by omega
        rw [foldPeriodic_ge σ hge, foldPeriodic_ge σ (by omega)]
        let r := (n - P') % L
        have hr_lt : r < L := Nat.mod_lt _ hL
        have hsub : n + 1 - P' = (n - P') + 1 := by omega
        have hmod_step : (n + 1 - P') % L = (r + 1) % L := by
          rw [hsub, Nat.add_mod, Nat.add_mod r 1 L, Nat.mod_mod]
        by_cases hlast : r + 1 < L
        · have hnext : (n + 1 - P') % L = r + 1 := by rw [hmod_step, Nat.mod_eq_of_lt hlast]
          rw [hnext, ← Nat.add_assoc]
          exact hst (P' + r)
        · have hr_eq : r + 1 = L := by omega
          have hnext : (n + 1 - P') % L = 0 := by rw [hmod_step, hr_eq, Nat.mod_self]
          rw [hnext, Nat.add_zero, ← hclose]
          have hidx : P' + L = P' + r + 1 := by omega
          rw [hidx]
          exact hst (P' + r)
  have h0_eq : cl.trace 0 = σ 0 := by
    dsimp only [cl]
    have hpos : 0 < P' := by omega
    exact foldPeriodic_lt σ hpos
  refine ⟨cl, rfl, rfl, ⟨?_, hstep_cl, ?_⟩, hproj_cl, ?_⟩
  · rw [h0_eq]
    exact ⟨⟨Classical.choose hinit, Classical.choose_spec hinit, rfl⟩, hc0⟩
  · intro k
    exact (satisfiesFair_iff_of_equiv
      (fun n => by rw [m.fairEnabled_iff k (cl.trace n), hproj_cl n])
      (fun n => by rw [m.fairTaken_iff_of_step (m.admittedOrStutterConcrete_imp_raw (hstep_cl n)), hproj_cl n, hproj_cl (n + 1)])).mpr (hfair_cond k)
  · intro φ
    exact evalLtlAt_iff_of_equiv
      (fun i k => by rw [hproj_cl k])
      (fun j k => by rw [hproj_cl k, hproj_cl (k + 1)]) φ 0

end Model
end
end TlxOptimization.ErasedTemporalRule

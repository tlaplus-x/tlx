/- Shared pass-agnostic temporal state-projection algebra (`TemporalProjectionRule`)
built directly over `Rules.lean` and `TemporalLogic.lean` (free of
`EquivSymCertificate.lean` / `OrbitQuotient.lean` dependencies so standalone
temporal projection certificates stay lightweight and fast to type-check).

Given concrete `ConstrainedSystem S`, reduced `ConstrainedSystem A`, projection
`project : S → A`, and inductive invariant `valid : S → Prop` together with
state/action atom and `WF`/`SF` fairness preservation obligations, this module
proves once for all temporal state projections:
- `fairEnabled_iff` (both graph-step enabledness over raw `Next` + stuttering
  and arbitrary raw enabledness predicates),
- forward projection (`trace_projects`) and backward lifting
  (`reduced_trace_lifts`) of infinite stuttering-closed admitted fair traces,
- full LTL verdict equivalence (`temporal_optimization_correct`),
- periodic reduced lasso representation (`ReducedLasso`) and conversion from
  `ConcreteLasso` (`ReducedLasso.ofConcreteLasso`), and
- bounded 2-round concrete lasso closure (`reduced_lasso_lifts_of_two_round_closure`)
  via `foldPeriodic`. -/
set_option autoImplicit false
namespace TlxOptimization.TemporalProjectionRule
open TlxOptimization
noncomputable section

/-- A periodic lasso `(pref, cyc)` (`cyc ≠ []`) in a reduced state space `A`. -/
structure ReducedLasso (A : Type) where
  pref : List A
  cyc : List A
  cyc_ne : cyc ≠ []

namespace ReducedLasso
variable {A : Type} (lasso : ReducedLasso A)

theorem cycLenPos : 0 < lasso.cyc.length :=
  Nat.pos_of_ne_zero (fun h => lasso.cyc_ne (List.eq_nil_of_length_eq_zero h))

def trace (n : Nat) : A :=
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

/-- Convert any `ConcreteLasso A` into a finite `ReducedLasso A` whose induced
trace agrees pointwise with `al.trace`. -/
def ofConcreteLasso (al : ConcreteLasso A) : ReducedLasso A where
  pref := (List.range al.prefixLen).map al.trace
  cyc := (List.range al.cycleLen).map (fun r => al.trace (al.prefixLen + r))
  cyc_ne := by
    intro h
    have hlen : ((List.range al.cycleLen).map (fun r => al.trace (al.prefixLen + r))).length = 0 := by
      rw [h]; rfl
    rw [List.length_map, List.length_range] at hlen
    have hpos := al.cycleLen_pos
    omega

theorem ofConcreteLasso_pref_length (al : ConcreteLasso A) :
    (ofConcreteLasso al).pref.length = al.prefixLen := by
  simp only [ofConcreteLasso, List.length_map, List.length_range]

theorem ofConcreteLasso_cyc_length (al : ConcreteLasso A) :
    (ofConcreteLasso al).cyc.length = al.cycleLen := by
  simp only [ofConcreteLasso, List.length_map, List.length_range]

private theorem concreteLasso_periodic_mul (al : ConcreteLasso A) :
    ∀ (q m : Nat), al.prefixLen ≤ m → al.trace (m + q * al.cycleLen) = al.trace m
  | 0, m, _ => by simp
  | q + 1, m, hm => by
      have h1 : m + (q + 1) * al.cycleLen = (m + q * al.cycleLen) + al.cycleLen := by
        rw [Nat.succ_mul, Nat.add_assoc]
      rw [h1, al.periodic (m + q * al.cycleLen) (by omega), concreteLasso_periodic_mul al q m hm]

theorem ofConcreteLasso_trace (al : ConcreteLasso A) (n : Nat) :
    (ofConcreteLasso al).trace n = al.trace n := by
  unfold trace
  have hplen : (ofConcreteLasso al).pref.length = al.prefixLen := ofConcreteLasso_pref_length al
  by_cases hlt : n < (ofConcreteLasso al).pref.length
  · simp only [hlt, ↓reduceDIte]
    simp only [ofConcreteLasso, List.getElem_map, List.getElem_range]
  · simp only [hlt, ↓reduceDIte]
    have hge : al.prefixLen ≤ n := by omega
    have hget : (ofConcreteLasso al).cyc[(n - (ofConcreteLasso al).pref.length) % (ofConcreteLasso al).cyc.length]'(Nat.mod_lt _ (ofConcreteLasso al).cycLenPos) =
        al.trace (al.prefixLen + (n - al.prefixLen) % al.cycleLen) := by
      simp only [ofConcreteLasso, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [hget]
    have hdiv : al.cycleLen * ((n - al.prefixLen) / al.cycleLen) + (n - al.prefixLen) % al.cycleLen =
        n - al.prefixLen := Nat.div_add_mod (n - al.prefixLen) al.cycleLen
    have hn_eq : n = (al.prefixLen + (n - al.prefixLen) % al.cycleLen) +
        ((n - al.prefixLen) / al.cycleLen) * al.cycleLen := by
      rw [Nat.mul_comm ((n - al.prefixLen) / al.cycleLen) al.cycleLen]
      omega
    have hper := concreteLasso_periodic_mul al ((n - al.prefixLen) / al.cycleLen)
      (al.prefixLen + (n - al.prefixLen) % al.cycleLen) (by omega)
    rw [← hn_eq] at hper
    exact hper.symm

end ReducedLasso

/-- Pass-agnostic temporal state-projection obligations connecting concrete
`ConstrainedSystem S` and reduced `ConstrainedSystem A` along `project : S → A`
under an inductive invariant `valid : S → Prop`. -/
structure TemporalProjection (S A : Type) (numState numAction numFair : Nat) where
  concrete : ConstrainedSystem S
  reduced : ConstrainedSystem A
  project : S → A
  valid : S → Prop := fun _ => True
  initialValid : ∀ s, concrete.toSystem.initial s → valid s
  closed : ∀ s t, valid s → concrete.toSystem.next s t → valid t
  initial : ∀ a, reduced.toSystem.initial a ↔ ∃ s, concrete.toSystem.initial s ∧ project s = a
  forward : ∀ s t, valid s → concrete.toSystem.next s t → reduced.toSystem.next (project s) (project t)
  backward : ∀ s a, valid s → reduced.toSystem.next (project s) a → ∃ t, concrete.toSystem.next s t ∧ project t = a
  constraint_iff : ∀ s, valid s → (concrete.constraint s ↔ reduced.constraint (project s))
  actionConstraint_iff : ∀ s t, valid s → concrete.toSystem.next s t →
    (concrete.actionConstraint s t ↔ reduced.actionConstraint (project s) (project t))
  concreteStateAtom : Fin numState → S → Prop
  reducedStateAtom : Fin numState → A → Prop
  stateAtom_iff : ∀ i s, valid s → (concreteStateAtom i s ↔ reducedStateAtom i (project s))
  concreteActionAtom : Fin numAction → S → S → Prop
  reducedActionAtom : Fin numAction → A → A → Prop
  actionAtom_iff : ∀ j s t, valid s → (concrete.toSystem.next s t ∨ s = t) →
    (concreteActionAtom j s t ↔ reducedActionAtom j (project s) (project t))
  fairStrong : Fin numFair → Bool
  fairEnabledIsGraph : Fin numFair → Bool := fun _ => true
  concreteFairTaken : Fin numFair → S → S → Prop
  reducedFairTaken : Fin numFair → A → A → Prop
  concreteFairRawEnabled : Fin numFair → S → Prop := fun _ _ => True
  reducedFairRawEnabled : Fin numFair → A → Prop := fun _ _ => True
  fairTaken_iff_of_step : ∀ k s t, valid s → (concrete.toSystem.next s t ∨ s = t) →
    (concreteFairTaken k s t ↔ reducedFairTaken k (project s) (project t))
  fairRawEnabled_iff : ∀ k s, valid s →
    (concreteFairRawEnabled k s ↔ reducedFairRawEnabled k (project s))

namespace TemporalProjection
variable {S A : Type} {numState numAction numFair : Nat}
  (tp : TemporalProjection S A numState numAction numFair)

def admittedInitConcrete (s : S) : Prop :=
  tp.concrete.toSystem.initial s ∧ tp.concrete.constraint s

def admittedStepConcrete (s t : S) : Prop :=
  tp.concrete.toSystem.next s t ∧ tp.concrete.constraint t ∧ tp.concrete.actionConstraint s t

def admittedOrStutterConcrete (s t : S) : Prop :=
  tp.admittedStepConcrete s t ∨ s = t

def rawOrStutterConcrete (s t : S) : Prop :=
  tp.concrete.toSystem.next s t ∨ s = t

theorem admittedOrStutterConcrete_imp_raw {s t : S}
    (h : tp.admittedOrStutterConcrete s t) : tp.rawOrStutterConcrete s t :=
  h.elim (fun ha => Or.inl ha.1) Or.inr

def admittedInitReduced (a : A) : Prop :=
  tp.reduced.toSystem.initial a ∧ tp.reduced.constraint a

def admittedStepReduced (a b : A) : Prop :=
  tp.reduced.toSystem.next a b ∧ tp.reduced.constraint b ∧ tp.reduced.actionConstraint a b

def admittedOrStutterReduced (a b : A) : Prop :=
  tp.admittedStepReduced a b ∨ a = b

def rawOrStutterReduced (a b : A) : Prop :=
  tp.reduced.toSystem.next a b ∨ a = b

theorem valid_of_admitted_trace {σ : Nat → S}
    (hinit : tp.admittedInitConcrete (σ 0))
    (hstep : ∀ n, tp.admittedOrStutterConcrete (σ n) (σ (n + 1))) :
    ∀ n, tp.valid (σ n)
  | 0 => tp.initialValid (σ 0) hinit.1
  | n + 1 => by
      have hv := valid_of_admitted_trace hinit hstep n
      rcases hstep n with ⟨hnext, _, _⟩ | heq
      · exact tp.closed (σ n) (σ (n + 1)) hv hnext
      · rw [← heq]; exact hv

/-- Graph-step fairness enabledness quantifies over raw `Next` successors and
stuttering (including `CONSTRAINT`/`ACTION_CONSTRAINT`-rejected successors),
matching TLC and `tlx-eval`'s `StateAtom::EnabledVia`, while traces still
restrict steps to `admittedOrStutterConcrete` / `admittedOrStutterReduced`. -/
def concreteFairEnabled (k : Fin numFair) (s : S) : Prop :=
  if tp.fairEnabledIsGraph k then
    ∃ t, tp.rawOrStutterConcrete s t ∧ tp.concreteFairTaken k s t
  else
    tp.concreteFairRawEnabled k s

def reducedFairEnabled (k : Fin numFair) (a : A) : Prop :=
  if tp.fairEnabledIsGraph k then
    ∃ b, tp.rawOrStutterReduced a b ∧ tp.reducedFairTaken k a b
  else
    tp.reducedFairRawEnabled k a

theorem fairEnabled_iff (k : Fin numFair) (s : S) (hvalid : tp.valid s) :
    tp.concreteFairEnabled k s ↔ tp.reducedFairEnabled k (tp.project s) := by
  unfold concreteFairEnabled reducedFairEnabled
  cases h : tp.fairEnabledIsGraph k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact tp.fairRawEnabled_iff k s hvalid
  · simp only [↓reduceIte]
    constructor
    · rintro ⟨t, hst, htk⟩
      refine ⟨tp.project t, ?_, (tp.fairTaken_iff_of_step k s t hvalid hst).mp htk⟩
      rcases hst with hnext | rfl
      · exact Or.inl (tp.forward s t hvalid hnext)
      · exact Or.inr rfl
    · rintro ⟨b, hsb, htk⟩
      rcases hsb with hnext | heq
      · obtain ⟨t, ht_next, ht_proj⟩ := tp.backward s b hvalid hnext
        have hst : tp.rawOrStutterConcrete s t := Or.inl ht_next
        refine ⟨t, hst, (tp.fairTaken_iff_of_step k s t hvalid hst).mpr ?_⟩
        rwa [ht_proj]
      · subst heq
        exact ⟨s, Or.inr rfl, (tp.fairTaken_iff_of_step k s s hvalid (Or.inr rfl)).mpr htk⟩

def ConcreteFairTrace (σ : Nat → S) : Prop :=
  tp.admittedInitConcrete (σ 0) ∧
  (∀ n, tp.admittedOrStutterConcrete (σ n) (σ (n + 1))) ∧
  ∀ k : Fin numFair,
    satisfiesFair (tp.fairStrong k)
      (fun n => tp.concreteFairEnabled k (σ n))
      (fun n => tp.concreteFairTaken k (σ n) (σ (n + 1)))

def ReducedFairTrace (τ : Nat → A) : Prop :=
  tp.admittedInitReduced (τ 0) ∧
  (∀ n, tp.admittedOrStutterReduced (τ n) (τ (n + 1))) ∧
  ∀ k : Fin numFair,
    satisfiesFair (tp.fairStrong k)
      (fun n => tp.reducedFairEnabled k (τ n))
      (fun n => tp.reducedFairTaken k (τ n) (τ (n + 1)))

def evalConcreteLtl (φ : LtlFormula numState numAction) (σ : Nat → S) (n : Nat) : Prop :=
  evalLtlAt (fun i k => tp.concreteStateAtom i (σ k))
    (fun j k => tp.concreteActionAtom j (σ k) (σ (k + 1))) φ n

def evalReducedLtl (φ : LtlFormula numState numAction) (τ : Nat → A) (n : Nat) : Prop :=
  evalLtlAt (fun i k => tp.reducedStateAtom i (τ k))
    (fun j k => tp.reducedActionAtom j (τ k) (τ (k + 1))) φ n

theorem trace_projects (σ : Nat → S) (hσ : tp.ConcreteFairTrace σ) :
    let τ : Nat → A := fun n => tp.project (σ n)
    tp.ReducedFairTrace τ ∧
      ∀ φ n, tp.evalConcreteLtl φ σ n ↔ tp.evalReducedLtl φ τ n := by
  rcases hσ with ⟨hinit, hstep, hfair⟩
  have hvalid : ∀ n, tp.valid (σ n) := tp.valid_of_admitted_trace hinit hstep
  refine ⟨⟨⟨(tp.initial _).mpr ⟨σ 0, hinit.1, rfl⟩, (tp.constraint_iff (σ 0) (hvalid 0)).mp hinit.2⟩,
      ?_, ?_⟩, ?_⟩
  · intro n
    rcases hstep n with ⟨hnext, hct, hact⟩ | heq
    · have hvt : tp.valid (σ (n + 1)) := tp.closed _ _ (hvalid n) hnext
      exact Or.inl ⟨tp.forward _ _ (hvalid n) hnext,
        (tp.constraint_iff _ hvt).mp hct,
        (tp.actionConstraint_iff _ _ (hvalid n) hnext).mp hact⟩
    · exact Or.inr (congrArg tp.project heq)
  · intro k
    exact (satisfiesFair_iff_of_equiv
      (fun n => tp.fairEnabled_iff k (σ n) (hvalid n))
      (fun n => tp.fairTaken_iff_of_step k (σ n) (σ (n + 1)) (hvalid n)
        (tp.admittedOrStutterConcrete_imp_raw (hstep n)))).mp (hfair k)
  · intro φ n
    exact evalLtlAt_iff_of_equiv
      (fun i k => tp.stateAtom_iff i (σ k) (hvalid k))
      (fun j k => tp.actionAtom_iff j (σ k) (σ (k + 1)) (hvalid k)
        (tp.admittedOrStutterConcrete_imp_raw (hstep k))) φ n

private theorem admittedStep_backward {s : S} {b : A}
    (hv : tp.valid s) (hstep : tp.admittedStepReduced (tp.project s) b) :
    ∃ t : S, tp.admittedStepConcrete s t ∧ tp.valid t ∧ tp.project t = b := by
  obtain ⟨t, hnext, hproj⟩ := tp.backward s b hv hstep.1
  have hvt : tp.valid t := tp.closed s t hv hnext
  have hct : tp.concrete.constraint t := (tp.constraint_iff t hvt).mpr (hproj.symm ▸ hstep.2.1)
  have hact : tp.concrete.actionConstraint s t :=
    (tp.actionConstraint_iff s t hv hnext).mpr (hproj.symm ▸ hstep.2.2)
  exact ⟨t, ⟨hnext, hct, hact⟩, hvt, hproj⟩

private def liftTraceSeq (τ : Nat → A)
    (hinit : tp.admittedInitReduced (τ 0))
    (hstep : ∀ n, tp.admittedOrStutterReduced (τ n) (τ (n + 1))) :
    (n : Nat) → { s : S // tp.valid s ∧ tp.project s = τ n }
  | 0 =>
      let hex := (tp.initial (τ 0)).mp hinit.1
      let s0 := Classical.choose hex
      let hs0 := Classical.choose_spec hex
      ⟨s0, tp.initialValid s0 hs0.1, hs0.2⟩
  | n + 1 =>
      let prev := liftTraceSeq τ hinit hstep n
      @dite _ (tp.admittedStepReduced (τ n) (τ (n + 1))) (Classical.propDecidable _)
        (fun hadm =>
          let hadm' : tp.admittedStepReduced (tp.project prev.val) (τ (n + 1)) := by
            rw [prev.property.2]; exact hadm
          let hex := tp.admittedStep_backward prev.property.1 hadm'
          ⟨Classical.choose hex, (Classical.choose_spec hex).2.1, (Classical.choose_spec hex).2.2⟩)
        (fun hnot =>
          have heq : τ n = τ (n + 1) := (hstep n).resolve_left hnot
          ⟨prev.val, prev.property.1, prev.property.2.trans heq⟩)

private theorem liftTraceSeq_init (τ : Nat → A)
    (hinit : tp.admittedInitReduced (τ 0))
    (hstep : ∀ n, tp.admittedOrStutterReduced (τ n) (τ (n + 1))) :
    tp.admittedInitConcrete (tp.liftTraceSeq τ hinit hstep 0).val := by
  dsimp only [liftTraceSeq]
  let hex := (tp.initial (τ 0)).mp hinit.1
  have hs0 := Classical.choose_spec hex
  have hv0 : tp.valid (Classical.choose hex) := tp.initialValid _ hs0.1
  exact ⟨hs0.1, (tp.constraint_iff _ hv0).mpr (hs0.2.symm ▸ hinit.2)⟩

private theorem liftTraceSeq_step (τ : Nat → A)
    (hinit : tp.admittedInitReduced (τ 0))
    (hstep : ∀ n, tp.admittedOrStutterReduced (τ n) (τ (n + 1))) (n : Nat) :
    tp.admittedOrStutterConcrete (tp.liftTraceSeq τ hinit hstep n).val
      (tp.liftTraceSeq τ hinit hstep (n + 1)).val := by
  dsimp only [liftTraceSeq]
  by_cases hadm : tp.admittedStepReduced (τ n) (τ (n + 1))
  · simp only [hadm, ↓reduceDIte]
    let prev := tp.liftTraceSeq τ hinit hstep n
    have hadm' : tp.admittedStepReduced (tp.project prev.val) (τ (n + 1)) := by
      rw [prev.property.2]; exact hadm
    exact Or.inl (Classical.choose_spec (tp.admittedStep_backward prev.property.1 hadm')).1
  · simp only [hadm, ↓reduceDIte]
    exact Or.inr rfl

theorem reduced_trace_lifts (τ : Nat → A) (hτ : tp.ReducedFairTrace τ) :
    ∃ σ : Nat → S,
      tp.ConcreteFairTrace σ ∧
      (∀ n, tp.project (σ n) = τ n) ∧
      (∀ φ n, tp.evalConcreteLtl φ σ n ↔ tp.evalReducedLtl φ τ n) := by
  rcases hτ with ⟨hinit, hstep, hfair⟩
  let seq := tp.liftTraceSeq τ hinit hstep
  let σ : Nat → S := fun n => (seq n).val
  have hvalid : ∀ n, tp.valid (σ n) := fun n => (seq n).property.1
  have hproj : ∀ n, tp.project (σ n) = τ n := fun n => (seq n).property.2
  have hst : ∀ n, tp.admittedOrStutterConcrete (σ n) (σ (n + 1)) := tp.liftTraceSeq_step τ hinit hstep
  refine ⟨σ, ⟨tp.liftTraceSeq_init τ hinit hstep, hst, ?_⟩, hproj, ?_⟩
  · intro k
    exact (satisfiesFair_iff_of_equiv
      (fun n => by rw [tp.fairEnabled_iff k (σ n) (hvalid n), hproj n])
      (fun n => by
        rw [tp.fairTaken_iff_of_step k (σ n) (σ (n + 1)) (hvalid n) (tp.admittedOrStutterConcrete_imp_raw (hst n)),
          hproj n, hproj (n + 1)])).mpr (hfair k)
  · intro φ n
    exact evalLtlAt_iff_of_equiv
      (fun i k => by rw [tp.stateAtom_iff i (σ k) (hvalid k), hproj k])
      (fun j k => by
        rw [tp.actionAtom_iff j (σ k) (σ (k + 1)) (hvalid k) (tp.admittedOrStutterConcrete_imp_raw (hst k)),
          hproj k, hproj (k + 1)]) φ n

theorem temporal_optimization_correct (φ : LtlFormula numState numAction) :
    (∀ σ, tp.ConcreteFairTrace σ → tp.evalConcreteLtl φ σ 0) ↔
    (∀ τ, tp.ReducedFairTrace τ → tp.evalReducedLtl φ τ 0) := by
  constructor
  · intro hconc τ hτ
    obtain ⟨σ, hσ, _, heval⟩ := tp.reduced_trace_lifts τ hτ
    exact (heval φ 0).mp (hconc σ hσ)
  · intro hred σ hσ
    obtain ⟨hτ, heval⟩ := tp.trace_projects σ hσ
    exact (heval φ 0).mpr (hred _ hτ)

/-- Given any concrete admitted trace `σ : Nat → S` lifting a fair reduced
lasso `lasso : ReducedLasso A` whose second cycle boundary closes
(`σ (P + L + L) = σ (P + L)`), folds `σ` via `foldPeriodic σ (P + L) L` into a
genuine `ConcreteLasso S` with `prefixLen = P + L`, `cycleLen = L`, exact
fairness, pointwise projection, and LTL equivalence at `0`. -/
theorem reduced_lasso_lifts_of_two_round_closure
    (lasso : ReducedLasso A)
    (hfair : tp.ReducedFairTrace lasso.trace)
    (σ : Nat → S)
    (hinit : tp.admittedInitConcrete (σ 0))
    (hstep : ∀ n, tp.admittedOrStutterConcrete (σ n) (σ (n + 1)))
    (hproj : ∀ n, tp.project (σ n) = lasso.trace n)
    (hclose : σ (lasso.pref.length + lasso.cyc.length + lasso.cyc.length) =
              σ (lasso.pref.length + lasso.cyc.length)) :
    ∃ cl : ConcreteLasso S,
      cl.prefixLen = lasso.pref.length + lasso.cyc.length ∧
      cl.cycleLen = lasso.cyc.length ∧
      tp.ConcreteFairTrace cl.trace ∧
      (∀ n, tp.project (cl.trace n) = lasso.trace n) ∧
      (∀ φ, tp.evalConcreteLtl φ cl.trace 0 ↔ tp.evalReducedLtl φ lasso.trace 0) := by
  let P := lasso.pref.length
  let L := lasso.cyc.length
  have hL : 0 < L := lasso.cycLenPos
  let P' := P + L
  let cl : ConcreteLasso S := {
    trace := foldPeriodic σ P' L
    prefixLen := P'
    cycleLen := L
    cycleLen_pos := hL
    periodic := foldPeriodic_periodic σ P' L
  }
  have hproj_cl : ∀ n, tp.project (cl.trace n) = lasso.trace n := by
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
  have hstep_cl : ∀ n, tp.admittedOrStutterConcrete (cl.trace n) (cl.trace (n + 1)) := by
    intro n
    dsimp only [cl]
    by_cases h1 : n + 1 < P'
    · rw [foldPeriodic_lt σ (by omega), foldPeriodic_lt σ h1]
      exact hstep n
    · by_cases h2 : n + 1 = P'
      · rw [foldPeriodic_lt σ (by omega), foldPeriodic_ge σ (by omega)]
        have hzero : (n + 1 - P') % L = 0 := by rw [h2, Nat.sub_self, Nat.zero_mod]
        rw [hzero, Nat.add_zero, ← h2]
        exact hstep n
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
          exact hstep (P' + r)
        · have hr_eq : r + 1 = L := by omega
          have hnext : (n + 1 - P') % L = 0 := by rw [hmod_step, hr_eq, Nat.mod_self]
          rw [hnext, Nat.add_zero, ← hclose]
          have hidx : P' + L = P' + r + 1 := by omega
          rw [hidx]
          exact hstep (P' + r)
  have h0_eq : cl.trace 0 = σ 0 := by
    dsimp only [cl]
    have hpos : 0 < P' := by omega
    exact foldPeriodic_lt σ hpos
  have hinit_cl : tp.admittedInitConcrete (cl.trace 0) := by
    rw [h0_eq]; exact hinit
  have hvalid_cl : ∀ n, tp.valid (cl.trace n) := tp.valid_of_admitted_trace hinit_cl hstep_cl
  refine ⟨cl, rfl, rfl, ⟨hinit_cl, hstep_cl, ?_⟩, hproj_cl, ?_⟩
  · intro k
    exact (satisfiesFair_iff_of_equiv
      (fun n => by rw [tp.fairEnabled_iff k (cl.trace n) (hvalid_cl n), hproj_cl n])
      (fun n => by
        rw [tp.fairTaken_iff_of_step k (cl.trace n) (cl.trace (n + 1)) (hvalid_cl n)
          (tp.admittedOrStutterConcrete_imp_raw (hstep_cl n)),
          hproj_cl n, hproj_cl (n + 1)])).mpr (hfair.2.2 k)
  · intro φ
    exact evalLtlAt_iff_of_equiv
      (fun i k => by rw [tp.stateAtom_iff i (cl.trace k) (hvalid_cl k), hproj_cl k])
      (fun j k => by
        rw [tp.actionAtom_iff j (cl.trace k) (cl.trace (k + 1)) (hvalid_cl k)
          (tp.admittedOrStutterConcrete_imp_raw (hstep_cl k)),
          hproj_cl k, hproj_cl (k + 1)]) φ 0

end TemporalProjection

/-- Generic periodic coordinatewise cycle-composition induction: given a
trace `τ : Nat → A` periodic from `P` with period `L`, a lifted hidden-state
sequence `hidden : Nat → (I → W)` evolving via `step (τ n) (τ (n + 1))`, and
a coordinate-map predicate `MapProp : (W → W) → Prop` closed under identity and
composition that each single coordinate step satisfies, `L` consecutive cycle
steps starting at any cycle boundary `base` (`P ≤ base`, `(base - P) % L = 0`)
act coordinatewise via a single fixed map `F : I → W → W` satisfying `MapProp`. -/
theorem periodic_coord_cycle_map
    {A I W : Type}
    (MapProp : (W → W) → Prop)
    (hId : MapProp (fun x => x))
    (hComp : ∀ {f g : W → W}, MapProp f → MapProp g → MapProp (fun x => g (f x)))
    (τ : Nat → A) (P L : Nat)
    (hper : ∀ n, P ≤ n → τ (n + L) = τ n)
    (step : A → A → (I → W) → (I → W))
    (hidden : Nat → (I → W))
    (hstep_rec : ∀ n, hidden (n + 1) = step (τ n) (τ (n + 1)) (hidden n))
    (hstep_coord : ∀ a b i, ∃ g : W → W, MapProp g ∧ ∀ h, step a b h i = g (h i)) :
    ∃ F : I → W → W,
      (∀ i, MapProp (F i)) ∧
      ∀ base, P ≤ base → (base - P) % L = 0 →
        ∀ i, hidden (base + L) i = F i (hidden base i) := by
  have hper_mul : ∀ q m0, P ≤ m0 → τ (m0 + q * L) = τ m0 := by
    intro q
    induction q with
    | zero => intro m0 _; simp
    | succ q ihq =>
      intro m0 hm0
      have h1 : m0 + (q + 1) * L = (m0 + q * L) + L := by rw [Nat.succ_mul, Nat.add_assoc]
      rw [h1, hper (m0 + q * L) (by omega), ihq m0 hm0]
  suffices hrec : ∀ k, k ≤ L →
      ∃ F : I → W → W,
        (∀ i, MapProp (F i)) ∧
        ∀ base, P ≤ base → (base - P) % L = 0 →
          ∀ i, hidden (base + k) i = F i (hidden base i) from hrec L (Nat.le_refl L)
  intro k hk
  induction k with
  | zero =>
    exact ⟨fun _ x => x, fun _ => hId, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨Fk, hFk, hEqk⟩ := ih (Nat.le_of_succ_le hk)
    have hcoord : ∀ i, ∃ g : W → W, MapProp g ∧
        ∀ h, step (τ (P + k)) (τ (P + k + 1)) h i = g (h i) :=
      fun i => hstep_coord (τ (P + k)) (τ (P + k + 1)) i
    let g : I → W → W := fun i => Classical.choose (hcoord i)
    have hg_prop : ∀ i, MapProp (g i) := fun i => (Classical.choose_spec (hcoord i)).1
    have hg_eq : ∀ i h, step (τ (P + k)) (τ (P + k + 1)) h i = g i (h i) :=
      fun i => (Classical.choose_spec (hcoord i)).2
    refine ⟨fun i x => g i (Fk i x), fun i => hComp (hFk i) (hg_prop i), ?_⟩
    intro base hP hmod i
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
    have hstep_at : hidden (base + (k + 1)) i = step (τ (base + k)) (τ (base + k + 1)) (hidden (base + k)) i := by
      have hidx : base + (k + 1) = (base + k) + 1 := by omega
      rw [hidx, hstep_rec (base + k)]
    rw [hstep_at, hτ0, hτ1, hg_eq i, hEqk base hP hmod i]

end
end TlxOptimization.TemporalProjectionRule

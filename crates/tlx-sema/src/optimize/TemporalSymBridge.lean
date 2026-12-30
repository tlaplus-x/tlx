/- Two-stage temporal composition bridge connecting any Stage-1
`TemporalProjectionRule.TemporalProjection` (`S → A`) with a Stage-2
`TemporalSymRule.TemporalSystem` (`A → Quotient ts.oq.setoid`) over
`OrbitQuotient.lean` and `TemporalSymCertificate.lean`.

Proves once for all temporal state projections composed with equivariant
symmetry:
- forward trace projection (`trace_projects`),
- backward infinite quotient-trace lifting (`quotient_trace_lifts`),
- full two-stage LTL verdict equivalence (`compose_temporal_symmetry`), and
- two-stage concrete periodic lasso lifting (`compose_quotient_lasso_lifts`)
  combining Stage-2 finite-orbit pigeonhole closure with any Stage-1 reduced
  lasso lifter. -/
set_option autoImplicit false
namespace TlxOptimization.TemporalProjectionRule
open TlxOptimization EquivRule TemporalSymRule
noncomputable section

/-- Agreement witnesses linking the reduced side of a Stage-1
`TemporalProjection` (`S → A`) with the concrete side of a Stage-2
`TemporalSymRule.TemporalSystem` (`A → QState ts.oq`). -/
structure TemporalSymBridge {d : Nat} {sizes : Fin d → Nat} {S A : Type}
    (ts : TemporalSystem sizes A) where
  tp : TemporalProjection S A ts.numStateAtoms ts.numActionAtoms ts.numFair
  initial_iff : ∀ a, tp.reduced.toSystem.initial a ↔ ts.oq.system.toSystem.initial a
  next_iff : ∀ a b, tp.reduced.toSystem.next a b ↔ ts.oq.system.toSystem.next a b
  constraint_iff : ∀ a, tp.reduced.constraint a ↔ ts.oq.system.constraint a
  actionConstraint_iff : ∀ a b, tp.reduced.actionConstraint a b ↔ ts.oq.system.actionConstraint a b
  stateAtom_iff : ∀ i a, tp.reducedStateAtom i a ↔ ts.stateAtom i a
  actionAtom_iff : ∀ j a b, tp.reducedActionAtom j a b ↔ ts.actionAtom j a b
  fairStrong_eq : ∀ k, tp.fairStrong k = ts.fairStrong k
  fairTaken_iff : ∀ k a b, tp.reducedFairTaken k a b ↔ ts.fairTaken k a b
  fairEnabled_iff : ∀ k a, tp.reducedFairEnabled k a ↔ ts.fairEnabled k a

namespace TemporalSymBridge
variable {d : Nat} {sizes : Fin d → Nat} {S A : Type}
  {ts : TemporalSystem sizes A} (br : TemporalSymBridge (S := S) ts)

/-- Composed two-stage projection `S → A → QState ts.oq`. -/
def project (s : S) : QState ts.oq :=
  ts.oq.symProject (br.tp.project s)

theorem admittedInit_iff (a : A) :
    br.tp.admittedInitReduced a ↔ ts.admittedInit a :=
  and_congr (br.initial_iff a) (br.constraint_iff a)

theorem admittedStep_iff (a b : A) :
    br.tp.admittedStepReduced a b ↔ ts.admittedStep a b :=
  and_congr (br.next_iff a b) (and_congr (br.constraint_iff b) (br.actionConstraint_iff a b))

theorem admittedOrStutter_iff (a b : A) :
    br.tp.admittedOrStutterReduced a b ↔ ts.admittedOrStutter a b :=
  or_congr (br.admittedStep_iff a b) ⟨Eq.symm, Eq.symm⟩

theorem reducedFairTrace_iff (τ : Nat → A) :
    br.tp.ReducedFairTrace τ ↔ ts.ConcreteFairTrace τ := by
  constructor
  · rintro ⟨hinit, hstep, hfair⟩
    refine ⟨⟨(br.admittedInit_iff (τ 0)).mp hinit, fun n => (br.admittedOrStutter_iff _ _).mp (hstep n)⟩, ?_⟩
    intro k
    have hk := (satisfiesFair_iff_of_equiv
      (fun n => br.fairEnabled_iff k (τ n))
      (fun n => br.fairTaken_iff k (τ n) (τ (n + 1)))).mp (hfair k)
    rwa [br.fairStrong_eq k] at hk
  · rintro ⟨⟨hinit, hstep⟩, hfair⟩
    refine ⟨(br.admittedInit_iff (τ 0)).mpr hinit, fun n => (br.admittedOrStutter_iff _ _).mpr (hstep n), ?_⟩
    intro k
    have hk := hfair k
    rw [← br.fairStrong_eq k] at hk
    exact (satisfiesFair_iff_of_equiv
      (fun n => br.fairEnabled_iff k (τ n))
      (fun n => br.fairTaken_iff k (τ n) (τ (n + 1)))).mpr hk

theorem evalReducedLtl_iff (φ : LtlFormula ts.numStateAtoms ts.numActionAtoms) (τ : Nat → A) (n : Nat) :
    br.tp.evalReducedLtl φ τ n ↔ ts.evalConcreteLtl φ τ n :=
  evalLtlAt_iff_of_equiv (fun i k => br.stateAtom_iff i (τ k))
    (fun j k => br.actionAtom_iff j (τ k) (τ (k + 1))) φ n

/-- Forward projection of a concrete fair trace in `S` through `A` to `QState ts.oq`. -/
theorem trace_projects (σ : Nat → S) (hσ : br.tp.ConcreteFairTrace σ) :
    let τ : Nat → QState ts.oq := fun n => br.project (σ n)
    let lbl : Nat → StepLabel ts.numActionAtoms ts.numFair :=
      fun n => ts.concreteLabel (br.tp.project (σ n)) (br.tp.project (σ (n + 1)))
    ts.QuotientFairTrace τ lbl ∧
      ∀ φ n, br.tp.evalConcreteLtl φ σ n ↔ ts.evalQuotientLtl φ τ lbl n := by
  obtain ⟨hmid_red, heval1⟩ := br.tp.trace_projects σ hσ
  have hmid_ts : ts.ConcreteFairTrace (fun n => br.tp.project (σ n)) :=
    (br.reducedFairTrace_iff _).mp hmid_red
  obtain ⟨hq, heval2⟩ := ts.trace_projects (fun n => br.tp.project (σ n)) hmid_ts
  refine ⟨hq, fun φ n => (heval1 φ n).trans ((br.evalReducedLtl_iff φ _ n).trans (heval2 φ n))⟩

/-- Backward lifting of an infinite fair quotient trace in `QState ts.oq` all
the way back to a concrete fair trace in `S`. -/
theorem quotient_trace_lifts (τ : Nat → QState ts.oq)
    (lbl : Nat → StepLabel ts.numActionAtoms ts.numFair)
    (hτ : ts.QuotientFairTrace τ lbl) :
    ∃ σ : Nat → S,
      br.tp.ConcreteFairTrace σ ∧
      (∀ n, br.project (σ n) = τ n) ∧
      (∀ n, ts.stepMatchesLabel (br.tp.project (σ n)) (br.tp.project (σ (n + 1))) (lbl n)) ∧
      (∀ φ n, br.tp.evalConcreteLtl φ σ n ↔ ts.evalQuotientLtl φ τ lbl n) := by
  obtain ⟨α, hα_fair, hα_proj, hα_lbl, hα_eval⟩ := ts.quotient_trace_lifts τ lbl hτ
  have hα_red : br.tp.ReducedFairTrace α := (br.reducedFairTrace_iff α).mpr hα_fair
  obtain ⟨σ, hσ_fair, hσ_proj, hσ_eval⟩ := br.tp.reduced_trace_lifts α hα_red
  refine ⟨σ, hσ_fair, fun n => by rw [project, hσ_proj n, hα_proj n], ?_, ?_⟩
  · intro n
    rw [hσ_proj n, hσ_proj (n + 1)]
    exact hα_lbl n
  · intro φ n
    exact (hσ_eval φ n).trans ((br.evalReducedLtl_iff φ α n).trans (hα_eval φ n))

/-- Two-stage LTL verdict equivalence between concrete `S` and quotient `QState ts.oq`. -/
theorem compose_temporal_symmetry (φ : LtlFormula ts.numStateAtoms ts.numActionAtoms) :
    (∀ σ, br.tp.ConcreteFairTrace σ → br.tp.evalConcreteLtl φ σ 0) ↔
    (∀ τ lbl, ts.QuotientFairTrace τ lbl → ts.evalQuotientLtl φ τ lbl 0) := by
  constructor
  · intro hconc τ lbl hτ
    obtain ⟨σ, hσ, _, _, heval⟩ := br.quotient_trace_lifts τ lbl hτ
    exact (heval φ 0).mp (hconc σ hσ)
  · intro hquot σ hσ
    obtain ⟨hτ, heval⟩ := br.trace_projects σ hσ
    exact (heval φ 0).mpr (hquot _ _ hτ)

/-- Two-stage concrete periodic lasso lifting: lifts a fair `QuotientLasso ts`
through Stage-2 finite-orbit pigeonhole (`ts.quotient_lasso_lifts`) to a
periodic fair lasso in `A`, and then through any Stage-1 lasso lifter
`hlift_lasso` all the way to a genuine `ConcreteLasso S`. -/
theorem compose_quotient_lasso_lifts
    (lasso : QuotientLasso ts)
    (hfair : ts.QuotientFairTrace lasso.trace lasso.labels)
    (orbit_cover : List A)
    (hcover : ∀ a', ts.oq.symProject a' = lasso.cycleEntry → a' ∈ orbit_cover)
    (hlift_lasso : ∀ (rl : ReducedLasso A), br.tp.ReducedFairTrace rl.trace →
      ∃ cl : ConcreteLasso S,
        br.tp.ConcreteFairTrace cl.trace ∧
        (∀ n, br.tp.project (cl.trace n) = rl.trace n) ∧
        (∀ φ, br.tp.evalConcreteLtl φ cl.trace 0 ↔ br.tp.evalReducedLtl φ rl.trace 0)) :
    ∃ cl : ConcreteLasso S,
      br.tp.ConcreteFairTrace cl.trace ∧
      (∀ n, br.project (cl.trace n) = lasso.trace n) ∧
      (∀ φ, br.tp.evalConcreteLtl φ cl.trace 0 ↔ ts.evalQuotientLtl φ lasso.trace lasso.labels 0) := by
  obtain ⟨al, _, _, _, _, _, _, hal_fair, hal_proj, hal_eval⟩ :=
    ts.quotient_lasso_lifts lasso hfair orbit_cover hcover
  let rl : ReducedLasso A := ReducedLasso.ofConcreteLasso al
  have hrl_eq : rl.trace = al.trace := funext (ReducedLasso.ofConcreteLasso_trace al)
  have hrl_fair : br.tp.ReducedFairTrace rl.trace := by
    rw [hrl_eq]
    exact (br.reducedFairTrace_iff al.trace).mpr hal_fair
  obtain ⟨cl, hcl_fair, hcl_proj, hcl_eval⟩ := hlift_lasso rl hrl_fair
  refine ⟨cl, hcl_fair, fun n => ?_, fun φ => ?_⟩
  · dsimp only [project]
    rw [hcl_proj n, hrl_eq]
    exact hal_proj n
  · have h1 := hcl_eval φ
    rw [hrl_eq] at h1
    exact h1.trans ((br.evalReducedLtl_iff φ al.trace 0).trans (hal_eval φ))

end TemporalSymBridge
end
end TlxOptimization.TemporalProjectionRule

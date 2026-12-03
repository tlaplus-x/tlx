def before := (model sem).concrete
def after := (model sem).reduced
def project (_sem : Semantics A) := (model _sem).project
theorem certificate : Certificate (before sem) (after sem) (project sem) :=
  (model sem).certificate
theorem optimization_correct :
    (∀ s, Reachable (before sem) s → (before sem).safe s) ↔
    (∀ a, Reachable (after sem) a → (after sem).safe a) :=
  (model sem).optimization_correct
theorem specification_correct :
    (∀ s, Reachable (withStuttering (before sem)) s → (before sem).safe s) ↔
    (∀ a, Reachable (withStuttering (after sem)) a → (after sem).safe a) :=
  (model sem).specification_correct
theorem counterexample_lifts {a} (ha : Reachable (after sem) a) (bad : ¬ (after sem).safe a) :
    ∃ s, Reachable (before sem) s ∧ project sem s = a ∧ ¬ (before sem).safe s :=
  (model sem).counterexample_lifts ha bad
theorem deadlock_preserved (s : State VarId groupSizes A) :
    (¬ ∃ t, (before sem).next s t) ↔ (¬ ∃ a, (after sem).next (project sem s) a) :=
  (model sem).deadlock_preserved s
theorem trace_projects (σ : Nat → State VarId groupSizes A)
    (hσ : (model sem).toTemporalSystem.ConcreteFairTrace σ) :
    let τ := fun n => project sem (σ n)
    let lbl := fun n => (model sem).toTemporalSystem.concreteLabel (σ n) (σ (n + 1))
    (model sem).toTemporalSystem.QuotientFairTrace τ lbl ∧
      ∀ φ n, (model sem).toTemporalSystem.evalConcreteLtl φ σ n ↔
        (model sem).toTemporalSystem.evalQuotientLtl φ τ lbl n :=
  (model sem).trace_projects σ hσ
theorem quotient_trace_lifts (τ : Nat → QState (model sem).oq)
    (lbl : Nat → StepLabel actionAtoms.length fairness.length)
    (hτ : (model sem).toTemporalSystem.QuotientFairTrace τ lbl) :
    ∃ σ : Nat → State VarId groupSizes A,
      (model sem).toTemporalSystem.ConcreteFairTrace σ ∧
      (∀ n, project sem (σ n) = τ n) ∧
      (∀ n, (model sem).toTemporalSystem.stepMatchesLabel (σ n) (σ (n + 1)) (lbl n)) ∧
      (∀ φ n, (model sem).toTemporalSystem.evalConcreteLtl φ σ n ↔
        (model sem).toTemporalSystem.evalQuotientLtl φ τ lbl n) :=
  (model sem).quotient_trace_lifts τ lbl hτ
theorem temporal_optimization_correct (φ : LtlFormula stateAtoms.length actionAtoms.length) :
    (∀ σ, (model sem).toTemporalSystem.ConcreteFairTrace σ →
      (model sem).toTemporalSystem.evalConcreteLtl φ σ 0) ↔
    (∀ τ lbl, (model sem).toTemporalSystem.QuotientFairTrace τ lbl →
      (model sem).toTemporalSystem.evalQuotientLtl φ τ lbl 0) :=
  (model sem).temporal_optimization_correct φ
theorem quotient_lasso_lifts
    (lasso : QuotientLasso (model sem).toTemporalSystem)
    (hfair : (model sem).toTemporalSystem.QuotientFairTrace lasso.trace lasso.labels)
    (orbit_cover : List (State VarId groupSizes A))
    (hcover : ∀ s', project sem s' = lasso.cycleEntry → s' ∈ orbit_cover) :
    ∃ (cl : ConcreteLasso (State VarId groupSizes A)) (i j : Nat),
      i < j ∧
      j ≤ orbit_cover.length ∧
      cl.prefixLen = lasso.pref.length + i * lasso.cyc.length ∧
      cl.cycleLen = (j - i) * lasso.cyc.length ∧
      (model sem).toTemporalSystem.ConcreteFairTrace cl.trace ∧
      (∀ n, project sem (cl.trace n) = lasso.trace n) ∧
      (∀ φ, (model sem).toTemporalSystem.evalConcreteLtl φ cl.trace 0 ↔
        (model sem).toTemporalSystem.evalQuotientLtl φ lasso.trace lasso.labels 0) :=
  (model sem).quotient_lasso_lifts lasso hfair orbit_cover hcover
theorem orbit_finite (q : QState (model sem).oq) :
    ∃ orbit_cover : List (State VarId groupSizes A),
      ∀ s', project sem s' = q → s' ∈ orbit_cover :=
  (model sem).orbit_finite q
#print axioms certificate
#print axioms optimization_correct
#print axioms specification_correct
#print axioms counterexample_lifts
#print axioms deadlock_preserved
#print axioms trace_projects
#print axioms quotient_trace_lifts
#print axioms temporal_optimization_correct
#print axioms quotient_lasso_lifts
#print axioms orbit_finite

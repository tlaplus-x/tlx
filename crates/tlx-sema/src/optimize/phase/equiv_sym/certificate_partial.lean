def before := (model sem).concrete
def after := (model sem).reduced
def project := (model sem).orbitQuotient.symProject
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
theorem orbit_key_equivalent (s t : State VarId groupSizes A) :
project sem s = project sem t ↔ Orbit s t :=
by
  dsimp only [project]
  rw [(model sem).orbitQuotient.orbit_key_equivalent]
  exact ⟨fun ⟨p, _, hp⟩ => ⟨p, hp⟩, fun ⟨p, hp⟩ => ⟨p, trivial, hp⟩⟩
theorem init_error_preserved :
(∃ s, (model sem).initErr s) ↔ (∃ a, (model sem).reducedInitErr a) :=
(model sem).init_error_preserved
theorem error_preserved (s : State VarId groupSizes A) :
(model sem).stateErr s ↔ (model sem).reducedErr (project sem s) :=
(model sem).error_preserved s
theorem error_reachable_preserved :
(∃ s, Reachable (before sem) s ∧ (model sem).stateErr s) ↔
(∃ a, Reachable (after sem) a ∧ (model sem).reducedErr a) :=
(model sem).error_reachable_preserved
#print axioms orbit_key_equivalent
#print axioms certificate
#print axioms optimization_correct
#print axioms specification_correct
#print axioms counterexample_lifts
#print axioms deadlock_preserved
#print axioms init_error_preserved
#print axioms error_preserved
#print axioms error_reachable_preserved

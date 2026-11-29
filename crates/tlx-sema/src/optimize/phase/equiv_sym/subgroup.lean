theorem generators_valid : generatorsValid consts generators = true := by decide
def before := (model sem).concrete
def after := (model sem).reduced
def project (_sem : Semantics A) := SubgroupSymRule.project (V := VarId) (sizes := groupSizes) (A := A) consts
theorem generated_subgroup_sound (word : List (FinPerm groupSizes)) (hw : ∀ fp ∈ word, fp ∈ generators)
    (s : State VarId groupSizes A) :
    ∃ p : GroupPerm groupSizes, SubgroupSymRule.fixesConsts consts p = true ∧
      (∀ k, p.toFun k = word.foldl (fun acc fp => fp.apply acc) k) ∧
      project sem (renameState p s) = project sem s := by
  obtain ⟨p, hfix, hfun⟩ := generated_word_in_subgroup generators_valid word hw
  exact ⟨p, hfix, hfun, SubgroupSymRule.project_rename hfix s⟩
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
project sem s = project sem t ↔ SubgroupOrbit consts s t :=
by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound (show (subgroupOrbits VarId groupSizes A consts).r s t from h)
#print axioms generators_valid
#print axioms generated_subgroup_sound
#print axioms orbit_key_equivalent
#print axioms certificate
#print axioms optimization_correct
#print axioms specification_correct
#print axioms counterexample_lifts
#print axioms deadlock_preserved

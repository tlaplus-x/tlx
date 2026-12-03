theorem generated_subgroup_sound (word : List (FinPerm groupSizes)) (hw : ∀ fp ∈ word, fp ∈ generators)
    (s : State VarId groupSizes A) :
    ∃ p : GroupPerm groupSizes, GeneratedMem generators p ∧ SubgroupSymRule.fixesConsts consts p = true ∧
      (∀ k, p.toFun k = word.foldl (fun acc fp => fp.apply acc) k) ∧
      project sem (renameState p s) = project sem s := by
  obtain ⟨p, hmem, hfun⟩ := generated_word_in_generatedSubgroup generators_valid word hw
  exact ⟨p, hmem, generatedMem_fixesConsts generators_valid hmem, hfun,
    (model sem).oq.symProject_rename hmem s⟩
theorem orbit_key_equivalent (s t : State VarId groupSizes A) :
    project sem s = project sem t ↔ GeneratedOrbit generators s t :=
  (model sem).orbit_key_equivalent s t
#print axioms generators_valid
#print axioms generated_subgroup_sound
#print axioms orbit_key_equivalent

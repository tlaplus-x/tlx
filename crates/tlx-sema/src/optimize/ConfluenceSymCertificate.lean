/- Composition of well-founded tau-confluence and Lipton right-mover action
   prioritization (`ConfluenceCertificate.lean`) with full-product and
   constant-stabilizing subgroup symmetry (`EquivSymCertificate.lean`,
   `OrbitQuotient.lean`, `SubgroupSymCertificate.lean`) over multi-dimensional
   4-category `SlotState` (Phase/Data/Nat/Set) for both unconstrained (`System`)
   and constrained (`ConstrainedSystem`) models, including `Int`-scalarset
   sort-safety (`checkConfluenceSymModelSorts`), with zero unproved bridge
   premises. -/
set_option autoImplicit false
namespace TlxOptimization.ConfluenceSymRule
open TlxOptimization ConfluenceRule EquivRule SubgroupSymRule

/- ===========================================================================
   1. Abstract Lifting of Unconstrained & Constrained Confluence onto `OrbitQuotient`
   =========================================================================== -/

section AbstractQuotient
noncomputable section

/-- Union of tau steps lifted to symmetry orbits. -/
def tauAllQ {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) (tauAll : S → S → Prop)
    (q r : Quotient oq.setoid) : Prop :=
  ∃ a b, oq.symProject a = q ∧ tauAll a b ∧ oq.symProject b = r

/-- Index-ordered prioritized tau selector evaluated on any chosen orbit
    representative `rep q` (need not itself be `G`-equivariant). -/
def tauPrioQ {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) (tauPrio : S → S → Prop)
    (rep : Quotient oq.setoid → S) (q r : Quotient oq.setoid) : Prop :=
  ∃ u, tauPrio (rep q) u ∧ oq.symProject u = r

/-- `G`-invariant well-founded measure lifted to symmetry orbits. -/
def measureQ {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) (measure : S → Nat)
    (hMeasure : ∀ p, oq.subgroup.mem p → ∀ s, measure (oq.rename p s) = measure s)
    (q : Quotient oq.setoid) : Nat :=
  Quotient.liftOn q measure (by
    rintro a b ⟨p, hp, rfl⟩
    exact (hMeasure p hp a).symm)

theorem confluence_on_orbit_quotient {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S)
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConfluenceCert oq.system.toSystem tauAll tauPrio measure)
    (hTauEquiv : ∀ p, oq.subgroup.mem p → ∀ s u, tauAll s u → tauAll (oq.rename p s) (oq.rename p u))
    (hMeasure : ∀ p, oq.subgroup.mem p → ∀ s, measure (oq.rename p s) = measure s)
    (rep : Quotient oq.setoid → S) (hRep : ∀ q, oq.symProject (rep q) = q) :
    ConfluenceCert oq.reduced (tauAllQ oq tauAll) (tauPrioQ oq tauPrio rep) (measureQ oq measure hMeasure) where
  tauPrio_sub := by
    rintro q r ⟨u, htu, hur⟩
    exact ⟨rep q, u, hRep q, cc.tauPrio_sub _ _ htu, hur⟩
  tau_sub := by
    rintro q r ⟨a, b, ha, htau, hb⟩
    exact ⟨a, b, ha, cc.tau_sub a b htau, hb⟩
  tau_det := by
    rintro q r₁ r₂ ⟨u₁, h₁, hr₁⟩ ⟨u₂, h₂, hr₂⟩
    have hu : u₁ = u₂ := cc.tau_det (rep q) u₁ u₂ h₁ h₂
    rw [← hr₁, ← hr₂, hu]
  tau_wf := by
    rintro q r ⟨a, b, rfl, htau, rfl⟩
    exact cc.tau_wf a b htau
  diamond := by
    rintro q r t ⟨a₁, b₁, ha₁, htau₁, hb₁⟩ ⟨a₂, c₂, ha₂, hnext₂, hc₂⟩
    have heq : oq.symProject a₁ = oq.symProject a₂ := ha₁.trans ha₂.symm
    obtain ⟨p, hp, hpa⟩ := Quotient.exact heq
    have htau₂ : tauAll a₂ (oq.rename p b₁) := by
      have h := hTauEquiv p hp a₁ b₁ htau₁
      rwa [hpa] at h
    have hb₂ : oq.symProject (oq.rename p b₁) = r := (oq.symProject_rename hp b₁).trans hb₁
    rcases cc.diamond a₂ (oq.rename p b₁) c₂ htau₂ hnext₂ with rfl | ⟨w, hbw, hcw⟩
    · exact Or.inl (hc₂.symm.trans hb₂)
    · exact Or.inr ⟨oq.symProject w, ⟨oq.rename p b₁, w, hb₂, hbw, rfl⟩, ⟨c₂, w, hc₂, hcw, rfl⟩⟩
  tau_safe_bwd := by
    rintro q r ⟨a, b, rfl, htau, rfl⟩ hsb
    exact cc.tau_safe_bwd a b htau hsb

theorem composed_safety_iff {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S)
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConfluenceCert oq.system.toSystem tauAll tauPrio measure)
    (hTauEquiv : ∀ p, oq.subgroup.mem p → ∀ s u, tauAll s u → tauAll (oq.rename p s) (oq.rename p u))
    (hMeasure : ∀ p, oq.subgroup.mem p → ∀ s, measure (oq.rename p s) = measure s)
    (rep : Quotient oq.setoid → S) (hRep : ∀ q, oq.symProject (rep q) = q) :
    (∀ s, Reachable oq.system.toSystem s → oq.system.toSystem.safe s) ↔
    (∀ q, Reachable (ConfluenceRule.reduced oq.reduced (tauPrioQ oq tauPrio rep)) q →
      (ConfluenceRule.reduced oq.reduced (tauPrioQ oq tauPrio rep)).safe q) :=
  oq.optimization_correct.trans
    (confluence_safety_iff (confluence_on_orbit_quotient oq cc hTauEquiv hMeasure rep hRep))

theorem composed_specification_iff {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S)
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConfluenceCert oq.system.toSystem tauAll tauPrio measure)
    (hTauEquiv : ∀ p, oq.subgroup.mem p → ∀ s u, tauAll s u → tauAll (oq.rename p s) (oq.rename p u))
    (hMeasure : ∀ p, oq.subgroup.mem p → ∀ s, measure (oq.rename p s) = measure s)
    (rep : Quotient oq.setoid → S) (hRep : ∀ q, oq.symProject (rep q) = q) :
    (∀ s, Reachable (withStuttering oq.system.toSystem) s → oq.system.toSystem.safe s) ↔
    (∀ q, Reachable (withStuttering (ConfluenceRule.reduced oq.reduced (tauPrioQ oq tauPrio rep))) q →
      (ConfluenceRule.reduced oq.reduced (tauPrioQ oq tauPrio rep)).safe q) :=
  oq.specification_correct.trans
    (confluence_specification_iff (confluence_on_orbit_quotient oq cc hTauEquiv hMeasure rep hRep))

theorem composed_counterexample_lifts {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S)
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConfluenceCert oq.system.toSystem tauAll tauPrio measure)
    (hTauEquiv : ∀ p, oq.subgroup.mem p → ∀ s u, tauAll s u → tauAll (oq.rename p s) (oq.rename p u))
    (hMeasure : ∀ p, oq.subgroup.mem p → ∀ s, measure (oq.rename p s) = measure s)
    (rep : Quotient oq.setoid → S) (hRep : ∀ q, oq.symProject (rep q) = q)
    {q : Quotient oq.setoid}
    (hr : Reachable (ConfluenceRule.reduced oq.reduced (tauPrioQ oq tauPrio rep)) q)
    (bad : ¬ (ConfluenceRule.reduced oq.reduced (tauPrioQ oq tauPrio rep)).safe q) :
    ∃ s, Reachable oq.system.toSystem s ∧ oq.symProject s = q ∧ ¬ oq.system.toSystem.safe s := by
  have ⟨hq, hbad⟩ :=
    confluence_counterexample_lifts (confluence_on_orbit_quotient oq cc hTauEquiv hMeasure rep hRep) hr bad
  exact oq.counterexample_lifts hq hbad

theorem composed_deadlock_iff {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S)
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConfluenceCert oq.system.toSystem tauAll tauPrio measure)
    (hTauEquiv : ∀ p, oq.subgroup.mem p → ∀ s u, tauAll s u → tauAll (oq.rename p s) (oq.rename p u))
    (hMeasure : ∀ p, oq.subgroup.mem p → ∀ s, measure (oq.rename p s) = measure s)
    (rep : Quotient oq.setoid → S) (hRep : ∀ q, oq.symProject (rep q) = q) :
    (∃ s, Reachable oq.system.toSystem s ∧ ¬ ∃ t, oq.system.toSystem.next s t) ↔
    (∃ q, Reachable (ConfluenceRule.reduced oq.reduced (tauPrioQ oq tauPrio rep)) q ∧
      ¬ ∃ r, (ConfluenceRule.reduced oq.reduced (tauPrioQ oq tauPrio rep)).next q r) := by
  have hSym :
      (∃ s, Reachable oq.system.toSystem s ∧ ¬ ∃ t, oq.system.toSystem.next s t) ↔
      (∃ q, Reachable oq.reduced q ∧ ¬ ∃ r, oq.reduced.next q r) := by
    constructor
    · rintro ⟨s, hs, hno⟩
      exact ⟨oq.symProject s, reachable_forward oq.symmetry_certificate hs, (oq.deadlock_preserved s).mp hno⟩
    · rintro ⟨q, hq, hno⟩
      obtain ⟨s, hs, rfl⟩ := reachable_backward oq.symmetry_certificate hq
      exact ⟨s, hs, (oq.deadlock_preserved s).mpr hno⟩
  exact hSym.trans (confluence_deadlock_iff (confluence_on_orbit_quotient oq cc hTauEquiv hMeasure rep hRep))

/-- Constrained orbit-quotient system matching `tlx-runtime`'s exact execution of
    tau-confluence prioritization on the chosen orbit representative `rep q`. -/
def composedConstrainedReduced {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) (tauPrio : S → S → Prop) (rep : Quotient oq.setoid → S) :
    ConstrainedSystem (Quotient oq.setoid) where
  initial q := ∃ s, oq.system.initial s ∧ oq.symProject s = q
  next q r := ∃ t, nextRed oq.system.next tauPrio (rep q) t ∧ oq.symProject t = r
  safe q := oq.constrainedReduced.safe q
  initSafe q := oq.constrainedReduced.initSafe q
  constraint q := oq.constrainedReduced.constraint q
  actionConstraint q r :=
    ∃ t, nextRed oq.system.next tauPrio (rep q) t ∧ oq.system.actionConstraint (rep q) t ∧ oq.symProject t = r
  actionSafe q r :=
    ∀ t, nextRed oq.system.next tauPrio (rep q) t → oq.symProject t = r → oq.system.actionSafe (rep q) t

private theorem tauAllQ_star_safe_bwd {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConfluenceCert oq.system.toSystem tauAll tauPrio measure)
    {q₁ q₂ : Quotient oq.setoid} (ht : TauStar (tauAllQ oq tauAll) q₁ q₂)
    (hs : oq.constrainedReduced.safe q₂) : oq.constrainedReduced.safe q₁ := by
  induction ht with
  | refl => exact hs
  | step hxy _ ih =>
    obtain ⟨a, b, rfl, htau, rfl⟩ := hxy
    exact cc.tau_safe_bwd a b htau (ih hs)

private theorem tauAllQ_star_constraint_iff {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConstrainedConfluenceCert oq.system tauAll tauPrio measure)
    {q₁ q₂ : Quotient oq.setoid} (ht : TauStar (tauAllQ oq tauAll) q₁ q₂) :
    oq.constrainedReduced.constraint q₁ ↔ oq.constrainedReduced.constraint q₂ := by
  induction ht with
  | refl => exact Iff.rfl
  | step hxy _ ih =>
    obtain ⟨a, b, rfl, htau, rfl⟩ := hxy
    exact (cc.tau_constraint_iff a b htau).trans ih

theorem composed_admitted_sub {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConstrainedConfluenceCert oq.system tauAll tauPrio measure)
    (rep : Quotient oq.setoid → S) (hRep : ∀ q, oq.symProject (rep q) = q)
    {q : Quotient oq.setoid} (hr : AdmittedReachable (composedConstrainedReduced oq tauPrio rep) q) :
    ∃ s, AdmittedReachable oq.system s ∧ oq.symProject s = q := by
  induction hr with
  | initial hi hc =>
    obtain ⟨s, hs, rfl⟩ := hi
    exact ⟨s, .initial hs hc, rfl⟩
  | @step q r _ _ hcr hac ih =>
    obtain ⟨s, hs, hps⟩ := ih
    obtain ⟨t', hred, hact', rfl⟩ := hac
    have heq : oq.symProject (rep q) = oq.symProject s := (hRep q).trans hps.symm
    obtain ⟨p, hp, hps'⟩ := Quotient.exact heq
    have hnext' : oq.system.next (rep q) t' := nextRed_sub cc.base hred
    have hnext : oq.system.next s (oq.rename p t') := by
      have h := oq.next_rename p hp (rep q) t' hnext'
      rwa [hps'] at h
    have hct : oq.system.constraint (oq.rename p t') := (oq.constraint_rename p hp t').mpr hcr
    have hact : oq.system.actionConstraint s (oq.rename p t') := by
      have h := (oq.actionConstraint_rename p hp (rep q) t').mpr hact'
      rwa [hps'] at h
    exact ⟨oq.rename p t', .step hs hnext hct hact, oq.symProject_rename hp t'⟩

private theorem composed_exists_nf {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConstrainedConfluenceCert oq.system tauAll tauPrio measure)
    (hMeasure : ∀ p, oq.subgroup.mem p → ∀ s, measure (oq.rename p s) = measure s)
    (rep : Quotient oq.setoid → S) (hRep : ∀ q, oq.symProject (rep q) = q)
    (q : Quotient oq.setoid) :
    ∃ q', TauStar (tauAllQ oq tauAll) q q' ∧
      (AdmittedReachable (composedConstrainedReduced oq tauPrio rep) q →
       AdmittedReachable (composedConstrainedReduced oq tauPrio rep) q') ∧
      ¬ ∃ u, tauPrio (rep q') u := by
  suffices h : ∀ n q, measureQ oq measure hMeasure q = n →
      ∃ q', TauStar (tauAllQ oq tauAll) q q' ∧
        (AdmittedReachable (composedConstrainedReduced oq tauPrio rep) q →
         AdmittedReachable (composedConstrainedReduced oq tauPrio rep) q') ∧
        ¬ ∃ u, tauPrio (rep q') u from
    h (measureQ oq measure hMeasure q) q rfl
  intro n
  refine Nat.strongRecOn n ?_
  intro k ih q hmq
  by_cases hen : ∃ u, tauPrio (rep q) u
  · obtain ⟨u, htu⟩ := hen
    let q₁ := oq.symProject u
    have htauAll : tauAll (rep q) u := cc.base.tauPrio_sub _ _ htu
    have hstepQ : tauAllQ oq tauAll q q₁ := ⟨rep q, u, hRep q, htauAll, rfl⟩
    have hlt : measureQ oq measure hMeasure q₁ < k := by
      have hmq' : measureQ oq measure hMeasure q = measure (rep q) := by
        have h := congrArg (measureQ oq measure hMeasure) (hRep q)
        exact h.symm
      rw [← hmq, hmq']
      exact cc.base.tau_wf (rep q) u htauAll
    obtain ⟨q', hq1q', hadm, hnf⟩ := ih (measureQ oq measure hMeasure q₁) hlt q₁ rfl
    refine ⟨q', .step hstepQ hq1q', fun hr => hadm ?_, hnf⟩
    have hred : nextRed oq.system.next tauPrio (rep q) u := by
      dsimp only [nextRed]
      have hen' : ∃ v, tauPrio (rep q) v := ⟨u, htu⟩
      simp [hen', htu]
    have hcq : oq.system.constraint (rep q) := by
      have hc : (composedConstrainedReduced oq tauPrio rep).constraint q :=
        admitted_implies_constraint (m := composedConstrainedReduced oq tauPrio rep) hr
      have h := congrArg (composedConstrainedReduced oq tauPrio rep).constraint (hRep q)
      exact h.mpr hc
    have hcu : (composedConstrainedReduced oq tauPrio rep).constraint q₁ :=
      (cc.tau_constraint_iff (rep q) u htauAll).mp hcq
    have hacu : (composedConstrainedReduced oq tauPrio rep).actionConstraint q q₁ :=
      ⟨u, hred, cc.tau_actionConstraint (rep q) u htauAll, rfl⟩
    exact .step hr ⟨u, hred, rfl⟩ hcu hacu
  · exact ⟨q, .refl, id, hen⟩

private theorem tauAllQ_star_diamond_concrete {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConstrainedConfluenceCert oq.system tauAll tauPrio measure)
    (hTauEquiv : ∀ p, oq.subgroup.mem p → ∀ s u, tauAll s u → tauAll (oq.rename p s) (oq.rename p u))
    (rep : Quotient oq.setoid → S) (hRep : ∀ q, oq.symProject (rep q) = q)
    {q₁ q₂ : Quotient oq.setoid} (ht : TauStar (tauAllQ oq tauAll) q₁ q₂) :
    ∀ {s t : S}, oq.symProject s = q₁ → oq.system.next s t →
      (TauStar (tauAllQ oq tauAll) (oq.symProject t) q₂ ∧
        oq.system.actionConstraint s t ∧ oq.system.actionSafe s t) ∨
      (∃ t' : S, TauStar (tauAllQ oq tauAll) (oq.symProject t) (oq.symProject t') ∧
        oq.system.next (rep q₂) t' ∧
        (oq.system.actionConstraint s t ↔ oq.system.actionConstraint (rep q₂) t') ∧
        (oq.system.actionSafe s t ↔ oq.system.actionSafe (rep q₂) t')) := by
  induction ht with
  | @refl q =>
    intro s t hqs hst
    have heq : oq.symProject s = oq.symProject (rep q) := hqs.trans (hRep q).symm
    obtain ⟨p, hp, hps⟩ := Quotient.exact heq
    have hnext' : oq.system.next (rep q) (oq.rename p t) := by
      have h := oq.next_rename p hp s t hst
      rwa [hps] at h
    have hac' : oq.system.actionConstraint s t ↔ oq.system.actionConstraint (rep q) (oq.rename p t) := by
      have h := oq.actionConstraint_rename p hp s t
      rw [hps] at h; exact h.symm
    have has' : oq.system.actionSafe s t ↔ oq.system.actionSafe (rep q) (oq.rename p t) := by
      have h := oq.actionSafe_rename p hp s t
      rw [hps] at h; exact h.symm
    right
    refine ⟨oq.rename p t, ?_, hnext', hac', has'⟩
    rw [oq.symProject_rename hp t]; exact .refl
  | @step qa qb qc hqab hqbc ih =>
    intro s t hqs hst
    obtain ⟨a, b, ha, htau_ab, hb⟩ := hqab
    have heq : oq.symProject a = oq.symProject s := ha.trans hqs.symm
    obtain ⟨p, hp, hpa⟩ := Quotient.exact heq
    have htau_su : tauAll s (oq.rename p b) := by
      have h := hTauEquiv p hp a b htau_ab
      rwa [hpa] at h
    have hub : oq.symProject (oq.rename p b) = qb := (oq.symProject_rename hp b).trans hb
    rcases cc.diamond_constrained s (oq.rename p b) t htau_su hst with rfl | ⟨w, huw, htw, hac_sw, has_sw⟩
    · left
      refine ⟨?_, cc.tau_actionConstraint s _ htau_su, cc.tau_actionSafe s _ htau_su⟩
      rwa [hub]
    · have htwQ : tauAllQ oq tauAll (oq.symProject t) (oq.symProject w) := ⟨t, w, rfl, htw, rfl⟩
      rcases ih hub huw with ⟨hwc, hac_uw, has_uw⟩ | ⟨t', hwt', hnext', hac_uw, has_uw⟩
      · exact Or.inl ⟨.step htwQ hwc, hac_sw.mpr hac_uw, has_sw.mpr has_uw⟩
      · exact Or.inr ⟨t', .step htwQ hwt', hnext', hac_sw.trans hac_uw, has_sw.trans has_uw⟩

theorem composed_admitted_reachable_to_red {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConstrainedConfluenceCert oq.system tauAll tauPrio measure)
    (hTauEquiv : ∀ p, oq.subgroup.mem p → ∀ s u, tauAll s u → tauAll (oq.rename p s) (oq.rename p u))
    (hMeasure : ∀ p, oq.subgroup.mem p → ∀ s, measure (oq.rename p s) = measure s)
    (rep : Quotient oq.setoid → S) (hRep : ∀ q, oq.symProject (rep q) = q)
    {s : S} (hr : AdmittedReachable oq.system s) :
    ∃ q, TauStar (tauAllQ oq tauAll) (oq.symProject s) q ∧
      AdmittedReachable (composedConstrainedReduced oq tauPrio rep) q := by
  induction hr with
  | initial hi hc =>
    exact ⟨oq.symProject _, .refl, .initial ⟨_, hi, rfl⟩ hc⟩
  | @step x y _ hxy hcy hacxy ih =>
    obtain ⟨q₁, hxq1, hr1⟩ := ih
    obtain ⟨q₂, hq12, hadm, hnf2⟩ := composed_exists_nf oq cc hMeasure rep hRep q₁
    have hxq2 : TauStar (tauAllQ oq tauAll) (oq.symProject x) q₂ := tauStar_trans hxq1 hq12
    have hr2 : AdmittedReachable (composedConstrainedReduced oq tauPrio rep) q₂ := hadm hr1
    rcases tauAllQ_star_diamond_concrete oq cc hTauEquiv rep hRep hxq2 rfl hxy with
      ⟨hyq2, _, _⟩ | ⟨t', hyt', hnext2, hacIff, _⟩
    · exact ⟨q₂, hyq2, hr2⟩
    · have hred : nextRed oq.system.next tauPrio (rep q₂) t' := by
        dsimp only [nextRed]; simp [hnf2, hnext2]
      have hct' : (composedConstrainedReduced oq tauPrio rep).constraint (oq.symProject t') :=
        (tauAllQ_star_constraint_iff oq cc hyt').mp hcy
      have hact' : (composedConstrainedReduced oq tauPrio rep).actionConstraint q₂ (oq.symProject t') :=
        ⟨t', hred, hacIff.mp hacxy, rfl⟩
      exact ⟨oq.symProject t', hyt', .step hr2 ⟨t', hred, rfl⟩ hct' hact'⟩

theorem composed_constrained_safety_iff {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConstrainedConfluenceCert oq.system tauAll tauPrio measure)
    (hTauEquiv : ∀ p, oq.subgroup.mem p → ∀ s u, tauAll s u → tauAll (oq.rename p s) (oq.rename p u))
    (hMeasure : ∀ p, oq.subgroup.mem p → ∀ s, measure (oq.rename p s) = measure s)
    (rep : Quotient oq.setoid → S) (hRep : ∀ q, oq.symProject (rep q) = q) :
    ConstrainedSafe oq.system ↔ ConstrainedSafe (composedConstrainedReduced oq tauPrio rep) := by
  constructor
  · rintro ⟨hmInit, hmStep⟩
    constructor
    · rintro q ⟨s, hi, rfl⟩
      exact hmInit s hi
    · intro q r hr ⟨t', hred, hpt'⟩
      obtain ⟨s, hs, hps⟩ := composed_admitted_sub oq cc rep hRep hr
      have heq : oq.symProject (rep q) = oq.symProject s := (hRep q).trans hps.symm
      obtain ⟨p, hp, hps'⟩ := Quotient.exact heq
      constructor
      · have hnext' : oq.system.next (rep q) t' := nextRed_sub cc.base hred
        have hnext : oq.system.next s (oq.rename p t') := by
          have h := oq.next_rename p hp (rep q) t' hnext'; rwa [hps'] at h
        have hst := (hmStep s (oq.rename p t') hs hnext).1
        rw [← hpt']
        exact (oq.safe_rename p hp t').mp hst
      · intro t'' hred'' _
        have hnext'' : oq.system.next (rep q) t'' := nextRed_sub cc.base hred''
        have hnext : oq.system.next s (oq.rename p t'') := by
          have h := oq.next_rename p hp (rep q) t'' hnext''; rwa [hps'] at h
        have has := (hmStep s (oq.rename p t'') hs hnext).2
        have h := oq.actionSafe_rename p hp (rep q) t''
        rw [hps'] at h
        exact h.mp has
  · rintro ⟨hrInit, hrStep⟩
    constructor
    · intro s hi
      exact hrInit (oq.symProject s) ⟨s, hi, rfl⟩
    · intro s t hs hst
      obtain ⟨q₁, hsq1, hr1⟩ := composed_admitted_reachable_to_red oq cc hTauEquiv hMeasure rep hRep hs
      obtain ⟨q₂, hq12, hadm, hnf2⟩ := composed_exists_nf oq cc hMeasure rep hRep q₁
      have hsq2 : TauStar (tauAllQ oq tauAll) (oq.symProject s) q₂ := tauStar_trans hsq1 hq12
      have hr2 : AdmittedReachable (composedConstrainedReduced oq tauPrio rep) q₂ := hadm hr1
      rcases tauAllQ_star_diamond_concrete oq cc hTauEquiv rep hRep hsq2 rfl hst with
        ⟨htq2, _, has⟩ | ⟨t', htt', hnext2, _, hasIff⟩
      · have hsafe2 : oq.constrainedReduced.safe q₂ :=
          admitted_safe_of_constrainedSafe ⟨hrInit, hrStep⟩ hr2
        exact ⟨tauAllQ_star_safe_bwd oq cc.base htq2 hsafe2, has⟩
      · have hred : nextRed oq.system.next tauPrio (rep q₂) t' := by
          dsimp only [nextRed]; simp [hnf2, hnext2]
        have ⟨hsafe', has'⟩ := hrStep q₂ (oq.symProject t') hr2 ⟨t', hred, rfl⟩
        exact ⟨tauAllQ_star_safe_bwd oq cc.base htt' hsafe', hasIff.mpr (has' t' hred rfl)⟩

theorem composed_constrained_init_counterexample_lifts {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) {tauPrio : S → S → Prop} (rep : Quotient oq.setoid → S)
    {q : Quotient oq.setoid}
    (hq : (composedConstrainedReduced oq tauPrio rep).initial q)
    (bad : ¬ ((composedConstrainedReduced oq tauPrio rep).safe q ∧
              (composedConstrainedReduced oq tauPrio rep).initSafe q)) :
    ∃ s, oq.system.initial s ∧ oq.symProject s = q ∧ ¬ (oq.system.safe s ∧ oq.system.initSafe s) := by
  obtain ⟨s, hi, rfl⟩ := hq
  exact ⟨s, hi, rfl, bad⟩

theorem composed_constrained_step_counterexample_lifts {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConstrainedConfluenceCert oq.system tauAll tauPrio measure)
    (rep : Quotient oq.setoid → S) (hRep : ∀ q, oq.symProject (rep q) = q)
    {q r : Quotient oq.setoid}
    (hq : AdmittedReachable (composedConstrainedReduced oq tauPrio rep) q)
    (hqr : (composedConstrainedReduced oq tauPrio rep).next q r)
    (bad : ¬ ((composedConstrainedReduced oq tauPrio rep).safe r ∧
              (composedConstrainedReduced oq tauPrio rep).actionSafe q r)) :
    ∃ s t, AdmittedReachable oq.system s ∧ oq.system.next s t ∧
      oq.symProject s = q ∧ oq.symProject t = r ∧ ¬ (oq.system.safe t ∧ oq.system.actionSafe s t) := by
  obtain ⟨s, hs, hps⟩ := composed_admitted_sub oq cc rep hRep hq
  have heq : oq.symProject (rep q) = oq.symProject s := (hRep q).trans hps.symm
  obtain ⟨p, hp, hps'⟩ := Quotient.exact heq
  by_cases hsafe : (composedConstrainedReduced oq tauPrio rep).safe r
  · have hnotact : ¬ (composedConstrainedReduced oq tauPrio rep).actionSafe q r := fun ha => bad ⟨hsafe, ha⟩
    apply Classical.byContradiction
    intro hnone
    apply hnotact
    intro t' hred' hpt'
    have hnext : oq.system.next s (oq.rename p t') := by
      have h := oq.next_rename p hp (rep q) t' (nextRed_sub cc.base hred'); rwa [hps'] at h
    apply Classical.byContradiction
    intro hbad'
    apply hnone
    refine ⟨s, oq.rename p t', hs, hnext, hps, (oq.symProject_rename hp t').trans hpt', fun hgood => ?_⟩
    have h := oq.actionSafe_rename p hp (rep q) t'
    rw [hps'] at h
    exact hbad' (h.mp hgood.2)
  · obtain ⟨t', hred', hpt'⟩ := hqr
    have hnext : oq.system.next s (oq.rename p t') := by
      have h := oq.next_rename p hp (rep q) t' (nextRed_sub cc.base hred'); rwa [hps'] at h
    refine ⟨s, oq.rename p t', hs, hnext, hps, (oq.symProject_rename hp t').trans hpt', fun hgood => ?_⟩
    apply hsafe
    rw [← hpt']
    exact (oq.safe_rename p hp t').mp hgood.1

theorem composed_constrained_deadlock_iff {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConstrainedConfluenceCert oq.system tauAll tauPrio measure)
    (hTauEquiv : ∀ p, oq.subgroup.mem p → ∀ s u, tauAll s u → tauAll (oq.rename p s) (oq.rename p u))
    (hMeasure : ∀ p, oq.subgroup.mem p → ∀ s, measure (oq.rename p s) = measure s)
    (rep : Quotient oq.setoid → S) (hRep : ∀ q, oq.symProject (rep q) = q) :
    (∃ s, AdmittedReachable oq.system s ∧ ¬ ∃ t, oq.system.next s t) ↔
    (∃ q, AdmittedReachable (composedConstrainedReduced oq tauPrio rep) q ∧
      ¬ ∃ r, (composedConstrainedReduced oq tauPrio rep).next q r) := by
  constructor
  · rintro ⟨s, hs, hno⟩
    obtain ⟨q, hsq, hrq⟩ := composed_admitted_reachable_to_red oq cc hTauEquiv hMeasure rep hRep hs
    cases hsq with
    | refl =>
      refine ⟨oq.symProject s, hrq, fun ⟨r, ⟨t', hred', _⟩⟩ => ?_⟩
      have heq : oq.symProject (rep (oq.symProject s)) = oq.symProject s := hRep _
      obtain ⟨p, hp, hps⟩ := Quotient.exact heq
      have h := oq.next_rename p hp (rep (oq.symProject s)) t' (nextRed_sub cc.base hred')
      rw [hps] at h
      exact hno ⟨oq.rename p t', h⟩
    | step hstep _ =>
      obtain ⟨a, b, ha, htau, _⟩ := hstep
      obtain ⟨p, hp, hpa⟩ := Quotient.exact ha
      have h := oq.next_rename p hp a b (cc.base.tau_sub a b htau)
      rw [hpa] at h
      exact False.elim (hno ⟨oq.rename p b, h⟩)
  · rintro ⟨q, hrq, hno⟩
    obtain ⟨s, hs, hps⟩ := composed_admitted_sub oq cc rep hRep hrq
    have hnotau : ¬ ∃ u, tauPrio (rep q) u := by
      rintro ⟨u, htu⟩
      apply hno
      refine ⟨oq.symProject u, ⟨u, ?_, rfl⟩⟩
      dsimp only [nextRed]
      have hen : ∃ v, tauPrio (rep q) v := ⟨u, htu⟩
      simp [hen, htu]
    refine ⟨s, hs, fun ⟨t, hst⟩ => ?_⟩
    have heq : oq.symProject s = oq.symProject (rep q) := hps.trans (hRep q).symm
    obtain ⟨p, hp, hps'⟩ := Quotient.exact heq
    have hnext' : oq.system.next (rep q) (oq.rename p t) := by
      have h := oq.next_rename p hp s t hst; rwa [hps'] at h
    apply hno
    refine ⟨oq.symProject (oq.rename p t), ⟨oq.rename p t, ?_, rfl⟩⟩
    dsimp only [nextRed]; simp [hnotau, hnext']

end
end AbstractQuotient

/- ===========================================================================
   2. Generic Indexed-Family Permutation Helpers (Shared by P/D/N/S/Act)
   =========================================================================== -/

abbrev KeyTag {d : Nat} (sizes : Fin d → Nat) := Nat × List (Key sizes)

def renameKeyTag {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) (tag : KeyTag sizes) : KeyTag sizes :=
  (tag.1, tag.2.map p.toFun)

theorem renameKeyTag_identity {d : Nat} {sizes : Fin d → Nat} (tag : KeyTag sizes) :
    renameKeyTag GroupPerm.identity tag = tag := by
  cases tag with
  | mk fam ks =>
    simp only [renameKeyTag, Prod.mk.injEq, true_and]
    induction ks with
    | nil => rfl
    | cons k rest ih => simp only [List.map_cons, ih]; cases k; rfl

theorem renameKeyTag_then {d : Nat} {sizes : Fin d → Nat} (p q : GroupPerm sizes) (tag : KeyTag sizes) :
    renameKeyTag (p.then q) tag = renameKeyTag q (renameKeyTag p tag) := by
  cases tag with
  | mk fam ks =>
    simp only [renameKeyTag, List.map_map, Prod.mk.injEq, true_and]
    apply List.map_congr_left; intro k _; cases k; rfl

def findIdx {N d : Nat} {sizes : Fin d → Nat}
    (info : Fin N → Option (KeyTag sizes)) (target : KeyTag sizes) : Option (Fin N) :=
  (List.finRange N).find? (fun j => decide (info j = some target))

def permIdx {N d : Nat} {sizes : Fin d → Nat}
    (info : Fin N → Option (KeyTag sizes)) (p : GroupPerm sizes) (i : Fin N) : Fin N :=
  match info i with
  | none => i
  | some tag => (findIdx info (renameKeyTag p tag)).getD i

def infoUnique {N d : Nat} {sizes : Fin d → Nat}
    (info : Fin N → Option (KeyTag sizes)) : Bool :=
  finAll N fun i => finAll N fun j =>
    match info i, info j with
    | some ti, some tj => if ti = tj then decide (i = j) else true
    | _, _ => true

def infoClosedByPerm {N d : Nat} {sizes : Fin d → Nat}
    (info : Fin N → Option (KeyTag sizes)) (p : GroupPerm sizes) : Bool :=
  finAll N fun i =>
    match info i with
    | none => true
    | some tag => (findIdx info (renameKeyTag p tag)).isSome

def allKeyTuples {d : Nat} (sizes : Fin d → Nat) : List (Fin d) → List (List (Key sizes))
  | [] => [[]]
  | g :: gs =>
    (List.finRange (sizes g)).flatMap fun idx =>
      (allKeyTuples sizes gs).map fun rest => ⟨g, idx⟩ :: rest

def infoAllSortKeys {N d : Nat} {sizes : Fin d → Nat}
    (info : Fin N → Option (KeyTag sizes)) : Bool :=
  finAll N fun i =>
    match info i with
    | none => true
    | some (fam, ks) =>
      (allKeyTuples sizes (ks.map (·.1))).all fun ks' =>
        (findIdx info (fam, ks')).isSome

def InfoClosed {N d : Nat} {sizes : Fin d → Nat}
    (info : Fin N → Option (KeyTag sizes)) (p : GroupPerm sizes) : Prop :=
  ∀ i tag, info i = some tag → ∃ j, info j = some (renameKeyTag p tag)

def InfoClosedTwoSided {N d : Nat} {sizes : Fin d → Nat}
    (info : Fin N → Option (KeyTag sizes)) (p : GroupPerm sizes) : Prop :=
  InfoClosed info p ∧ InfoClosed info p.inverse

private theorem findIdx_some_info {N d : Nat} {sizes : Fin d → Nat}
    {info : Fin N → Option (KeyTag sizes)} {target : KeyTag sizes} {j : Fin N}
    (h : findIdx info target = some j) : info j = some target := by
  unfold findIdx at h
  have hs := List.find?_some (p := fun j => decide (info j = some target)) h
  exact decide_eq_true_eq.mp hs

theorem infoUnique_inj {N d : Nat} {sizes : Fin d → Nat}
    {info : Fin N → Option (KeyTag sizes)} (huniq : infoUnique info = true)
    {i j : Fin N} {tag : KeyTag sizes} (hi : info i = some tag) (hj : info j = some tag) :
    i = j := by
  have h := finAll_eq_true (finAll_eq_true huniq i) j
  simp only [hi, hj, ite_true, decide_eq_true_eq] at h
  exact h

theorem findIdx_some_iff {N d : Nat} {sizes : Fin d → Nat}
    {info : Fin N → Option (KeyTag sizes)} (huniq : infoUnique info = true)
    {target : KeyTag sizes} {j : Fin N} :
    findIdx info target = some j ↔ info j = some target := by
  constructor
  · exact findIdx_some_info
  · intro hj
    cases hfind : findIdx info target with
    | none =>
      unfold findIdx at hfind
      have hfalse := List.find?_eq_none.mp hfind j (List.mem_finRange j)
      simp [hj] at hfalse
    | some k =>
      rw [infoUnique_inj huniq (findIdx_some_info hfind) hj]

private theorem mem_allKeyTuples {d : Nat} {sizes : Fin d → Nat}
    (p : GroupPerm sizes) (ks : List (Key sizes)) :
    ks.map p.toFun ∈ allKeyTuples sizes (ks.map (·.1)) := by
  induction ks with
  | nil => exact List.mem_cons_self
  | cons k rest ih =>
    cases k with
    | mk g idx =>
      simp only [List.map_cons, allKeyTuples, List.mem_flatMap, List.mem_map]
      exact ⟨(p g).toFun idx, List.mem_finRange _, rest.map p.toFun, ih, rfl⟩

theorem infoAllSortKeys_closed {N d : Nat} {sizes : Fin d → Nat}
    {info : Fin N → Option (KeyTag sizes)} (h : infoAllSortKeys info = true)
    (p : GroupPerm sizes) : InfoClosed info p := by
  intro i tag hi
  cases tag with
  | mk fam ks =>
    have hi' := finAll_eq_true h i
    simp only [hi] at hi'
    have hmem := List.all_eq_true.mp hi' (ks.map p.toFun) (mem_allKeyTuples p ks)
    cases hfind : findIdx info (fam, ks.map p.toFun) with
    | none => simp [hfind] at hmem
    | some j => exact ⟨j, findIdx_some_info hfind⟩

theorem infoAllSortKeys_closedTwoSided {N d : Nat} {sizes : Fin d → Nat}
    {info : Fin N → Option (KeyTag sizes)} (h : infoAllSortKeys info = true)
    (p : GroupPerm sizes) : InfoClosedTwoSided info p :=
  ⟨infoAllSortKeys_closed h p, infoAllSortKeys_closed h p.inverse⟩

theorem infoClosedByPerm_sound {N d : Nat} {sizes : Fin d → Nat}
    {info : Fin N → Option (KeyTag sizes)} {p : GroupPerm sizes}
    (h : infoClosedByPerm info p = true) : InfoClosed info p := by
  intro i tag hi
  have hi' := finAll_eq_true h i
  simp only [hi] at hi'
  cases hfind : findIdx info (renameKeyTag p tag) with
  | none => simp [hfind] at hi'
  | some j => exact ⟨j, findIdx_some_info hfind⟩

theorem infoClosedTwoSided_identity {N d : Nat} {sizes : Fin d → Nat}
    (info : Fin N → Option (KeyTag sizes)) : InfoClosedTwoSided info GroupPerm.identity := by
  have h : InfoClosed info GroupPerm.identity := fun i tag hi => ⟨i, by rw [renameKeyTag_identity]; exact hi⟩
  exact ⟨h, h⟩

theorem infoClosedTwoSided_then {N d : Nat} {sizes : Fin d → Nat}
    {info : Fin N → Option (KeyTag sizes)} {p q : GroupPerm sizes}
    (hp : InfoClosedTwoSided info p) (hq : InfoClosedTwoSided info q) :
    InfoClosedTwoSided info (p.then q) := by
  refine ⟨?_, ?_⟩
  · intro i tag hi
    obtain ⟨j, hj⟩ := hp.1 i tag hi
    obtain ⟨k, hk⟩ := hq.1 j _ hj
    exact ⟨k, by rw [renameKeyTag_then]; exact hk⟩
  · intro i tag hi
    obtain ⟨j, hj⟩ := hq.2 i tag hi
    obtain ⟨k, hk⟩ := hp.2 j _ hj
    have hinv : (p.then q).inverse = q.inverse.then p.inverse := GroupPerm.ext fun _ _ => rfl
    exact ⟨k, by rw [hinv, renameKeyTag_then]; exact hk⟩

theorem infoClosedTwoSided_inverse {N d : Nat} {sizes : Fin d → Nat}
    {info : Fin N → Option (KeyTag sizes)} {p : GroupPerm sizes}
    (hp : InfoClosedTwoSided info p) : InfoClosedTwoSided info p.inverse :=
  ⟨hp.2, fun i tag hi => by
    have hinv : p.inverse.inverse = p := GroupPerm.ext fun _ _ => rfl
    rw [hinv]; exact hp.1 i tag hi⟩

theorem info_permIdx {N d : Nat} {sizes : Fin d → Nat}
    {info : Fin N → Option (KeyTag sizes)} (huniq : infoUnique info = true)
    {p : GroupPerm sizes} (hcl : InfoClosed info p) (i : Fin N) :
    info (permIdx info p i) = (info i).map (renameKeyTag p) := by
  cases hi : info i with
  | none => simp [permIdx, hi]
  | some tag =>
    obtain ⟨j, hj⟩ := hcl i tag hi
    simp only [permIdx, hi, Option.map_some]
    rw [(findIdx_some_iff huniq).mpr hj]
    exact hj

theorem permIdx_identity {N d : Nat} {sizes : Fin d → Nat}
    {info : Fin N → Option (KeyTag sizes)} (huniq : infoUnique info = true) (i : Fin N) :
    permIdx info GroupPerm.identity i = i := by
  have hinfo := info_permIdx huniq (infoClosedTwoSided_identity info).1 i
  cases hi : info i with
  | none => simp [permIdx, hi]
  | some tag =>
    rw [hi, Option.map_some, renameKeyTag_identity] at hinfo
    exact infoUnique_inj huniq hinfo hi

theorem permIdx_then {N d : Nat} {sizes : Fin d → Nat}
    {info : Fin N → Option (KeyTag sizes)} (huniq : infoUnique info = true)
    {p q : GroupPerm sizes} (hp : InfoClosed info p) (hq : InfoClosed info q) (i : Fin N) :
    permIdx info (p.then q) i = permIdx info q (permIdx info p i) := by
  have hcl : InfoClosed info (p.then q) := fun idx tag hidx => by
    obtain ⟨j, hj⟩ := hp idx tag hidx
    obtain ⟨k, hk⟩ := hq j _ hj
    exact ⟨k, by rw [renameKeyTag_then]; exact hk⟩
  cases hi : info i with
  | none => simp [permIdx, hi]
  | some tag =>
    have h1 := info_permIdx huniq hcl i
    rw [hi, Option.map_some, renameKeyTag_then] at h1
    have h2 := info_permIdx huniq hp i
    rw [hi, Option.map_some] at h2
    have h3 := info_permIdx huniq hq (permIdx info p i)
    rw [h2, Option.map_some] at h3
    exact infoUnique_inj huniq h1 h3

theorem permIdx_inverse {N d : Nat} {sizes : Fin d → Nat}
    {info : Fin N → Option (KeyTag sizes)} (huniq : infoUnique info = true)
    {p : GroupPerm sizes} (hp : InfoClosedTwoSided info p) (i : Fin N) :
    permIdx info p.inverse (permIdx info p i) = i := by
  rw [← permIdx_then huniq hp.1 hp.2 i]
  have hid : p.then p.inverse = GroupPerm.identity := GroupPerm.ext fun g k => (p g).left k
  rw [hid]; exact permIdx_identity huniq i

theorem permIdx_inverse_right {N d : Nat} {sizes : Fin d → Nat}
    {info : Fin N → Option (KeyTag sizes)} (huniq : infoUnique info = true)
    {p : GroupPerm sizes} (hp : InfoClosedTwoSided info p) (i : Fin N) :
    permIdx info p (permIdx info p.inverse i) = i := by
  rw [← permIdx_then huniq hp.2 hp.1 i]
  have hid : p.inverse.then p = GroupPerm.identity := GroupPerm.ext fun g k => (p g).right k
  rw [hid]; exact permIdx_identity huniq i

private theorem foldlAdd_map {α β : Type} (f : β → Nat) (g : α → β) (xs : List α) :
    foldlAdd f (xs.map g) = foldlAdd (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, foldlAdd, List.foldl_cons, Nat.zero_add]
    rw [foldlAdd_shift f (rest.map g) (f (g x)), foldlAdd_shift (fun y => f (g y)) rest (f (g x)), ih]

private theorem foldlAdd_perm {α : Type} (f : α → Nat) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    foldlAdd f l₁ = foldlAdd f l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    simp only [foldlAdd, List.foldl_cons, Nat.zero_add]
    rw [foldlAdd_shift f _ (f x), foldlAdd_shift f _ (f x), ih]
  | swap x y l =>
    simp only [foldlAdd, List.foldl_cons, Nat.zero_add]
    rw [foldlAdd_shift f l (f y + f x), foldlAdd_shift f l (f x + f y)]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem foldlAdd_bijection {N : Nat} (f : Fin N → Nat) (π πInv : Fin N → Fin N)
    (hL : ∀ i, πInv (π i) = i) (hR : ∀ i, π (πInv i) = i) :
    foldlAdd (fun i => f (π i)) (List.finRange N) = foldlAdd f (List.finRange N) := by
  rw [← foldlAdd_map f π (List.finRange N)]
  apply foldlAdd_perm
  have hnd₁ : ((List.finRange N).map π).Nodup :=
    List.Pairwise.map π (fun a b hne heq => hne (by have := congrArg πInv heq; rwa [hL a, hL b] at this))
      (List.nodup_finRange N)
  exact (List.perm_ext_iff_of_nodup hnd₁ (List.nodup_finRange N)).mpr (fun j => by
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨πInv j, hR j⟩)

/- ===========================================================================
   3. Recursive `VarLayout`, `SymMonoGuard`, `formStutterTrue`, and `permEquivOk`
   =========================================================================== -/

inductive SlotRef (PCount DCount NCount SCount : Nat) where
  | phase (i : Fin PCount)
  | data (j : Fin DCount)
  | nat (k : Fin NCount)
  | set (l : Fin SCount)
  deriving DecidableEq

inductive MapKey {d : Nat} (sizes : Fin d → Nat) where
  | key (k : Key sizes)
  | atom (a : ConstAtom)
  deriving DecidableEq

def MapKey.rename {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) : MapKey sizes → MapKey sizes
  | .key k => .key (p.toFun k)
  | .atom a => .atom a

theorem MapKey.rename_identity {d : Nat} {sizes : Fin d → Nat} (mk : MapKey sizes) :
    mk.rename GroupPerm.identity = mk := by
  cases mk with
  | key k => cases k; rfl
  | atom _ => rfl

theorem MapKey.rename_then {d : Nat} {sizes : Fin d → Nat} (p q : GroupPerm sizes) (mk : MapKey sizes) :
    mk.rename (p.then q) = (mk.rename p).rename q := by
  cases mk with
  | key k => cases k; rfl
  | atom _ => rfl

theorem MapKey.rename_right {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) (mk : MapKey sizes) :
    (mk.rename p.inverse).rename p = mk := by
  cases mk with
  | key k => exact congrArg MapKey.key (GroupPerm.right p k)
  | atom _ => rfl

theorem MapKey.rename_left {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) (mk : MapKey sizes) :
    (mk.rename p).rename p.inverse = mk := by
  cases mk with
  | key k => exact congrArg MapKey.key (GroupPerm.left p k)
  | atom _ => rfl

/-- Recursive fixed-domain slot tree layout covering scalars, 1D/2D/3D nested
    maps, and fixed-schema records (represented as `.map` with `ConstAtom.id`
    field keys). -/
inductive VarLayout {d : Nat} (sizes : Fin d → Nat) (PCount DCount NCount SCount : Nat) where
  | scalar (slot : SlotRef PCount DCount NCount SCount)
  | map (entries : List (MapKey sizes × VarLayout sizes PCount DCount NCount SCount))

def permSlotRef {d PCount DCount NCount SCount : Nat} {sizes : Fin d → Nat}
    (phaseInfo : Fin PCount → Option (KeyTag sizes))
    (dataInfo : Fin DCount → Option (KeyTag sizes))
    (natInfo : Fin NCount → Option (KeyTag sizes))
    (setInfo : Fin SCount → Option (KeyTag sizes))
    (p : GroupPerm sizes) : SlotRef PCount DCount NCount SCount → SlotRef PCount DCount NCount SCount
  | .phase i => .phase (permIdx phaseInfo p i)
  | .data j => .data (permIdx dataInfo p j)
  | .nat k => .nat (permIdx natInfo p k)
  | .set l => .set (permIdx setInfo p l)

/-- Fuel-bounded structurally recursive two-sided equivariance checker between
    two `VarLayout` subtrees under `p` (forward) and `p.inverse` (backward).
    Structural recursion on `Nat` ensures Lean 4's kernel `decide` tactic
    reduces `allGensEquiv` directly without `WellFounded.fix`. -/
def varLayoutPermEquivAux {d PCount DCount NCount SCount : Nat} {sizes : Fin d → Nat}
    (phaseInfo : Fin PCount → Option (KeyTag sizes))
    (dataInfo : Fin DCount → Option (KeyTag sizes))
    (natInfo : Fin NCount → Option (KeyTag sizes))
    (setInfo : Fin SCount → Option (KeyTag sizes))
    (p : GroupPerm sizes) :
    Nat → VarLayout sizes PCount DCount NCount SCount → VarLayout sizes PCount DCount NCount SCount → Bool
  | 0, _, _ => false
  | _ + 1, .scalar sr₁, .scalar sr₂ =>
    decide (permSlotRef phaseInfo dataInfo natInfo setInfo p sr₁ = sr₂)
  | n + 1, .map es₁, .map es₂ =>
    es₁.all (fun e₁ =>
      es₂.any (fun e₂ =>
        decide (e₂.1 = e₁.1.rename p) &&
        varLayoutPermEquivAux phaseInfo dataInfo natInfo setInfo p n e₁.2 e₂.2)) &&
    es₂.all (fun e₂ =>
      es₁.any (fun e₁ =>
        decide (e₁.1 = e₂.1.rename p.inverse) &&
        varLayoutPermEquivAux phaseInfo dataInfo natInfo setInfo p n e₁.2 e₂.2))
  | _ + 1, _, _ => false

def varLayoutPermEquiv {d PCount DCount NCount SCount : Nat} {sizes : Fin d → Nat}
    (phaseInfo : Fin PCount → Option (KeyTag sizes))
    (dataInfo : Fin DCount → Option (KeyTag sizes))
    (natInfo : Fin NCount → Option (KeyTag sizes))
    (setInfo : Fin SCount → Option (KeyTag sizes))
    (p : GroupPerm sizes)
    (vl₁ vl₂ : VarLayout sizes PCount DCount NCount SCount) : Bool :=
  varLayoutPermEquivAux phaseInfo dataInfo natInfo setInfo p 16 vl₁ vl₂

def VarLayoutPermEquiv {d PCount DCount NCount SCount : Nat} {sizes : Fin d → Nat}
    (phaseInfo : Fin PCount → Option (KeyTag sizes))
    (dataInfo : Fin DCount → Option (KeyTag sizes))
    (natInfo : Fin NCount → Option (KeyTag sizes))
    (setInfo : Fin SCount → Option (KeyTag sizes))
    (p : GroupPerm sizes)
    (vl₁ vl₂ : VarLayout sizes PCount DCount NCount SCount) : Prop :=
  match vl₁, vl₂ with
  | .scalar sr₁, .scalar sr₂ =>
    permSlotRef phaseInfo dataInfo natInfo setInfo p sr₁ = sr₂
  | .map es₁, .map es₂ =>
    (∀ e₁ ∈ es₁, ∃ e₂ ∈ es₂, e₂.1 = e₁.1.rename p ∧
      VarLayoutPermEquiv phaseInfo dataInfo natInfo setInfo p e₁.2 e₂.2) ∧
    (∀ e₂ ∈ es₂, ∃ e₁, ∃ (_ : e₁ ∈ es₁), e₁.1 = e₂.1.rename p.inverse ∧
      VarLayoutPermEquiv phaseInfo dataInfo natInfo setInfo p e₁.2 e₂.2)
  | _, _ => False
termination_by sizeOf vl₁
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹e₁ ∈ es₁›
    cases e₁; simp_all; omega

theorem varLayoutPermEquivAux_sound {d PCount DCount NCount SCount : Nat} {sizes : Fin d → Nat}
    {phaseInfo : Fin PCount → Option (KeyTag sizes)}
    {dataInfo : Fin DCount → Option (KeyTag sizes)}
    {natInfo : Fin NCount → Option (KeyTag sizes)}
    {setInfo : Fin SCount → Option (KeyTag sizes)}
    {p : GroupPerm sizes} :
    ∀ {fuel : Nat} {vl₁ vl₂ : VarLayout sizes PCount DCount NCount SCount},
      varLayoutPermEquivAux phaseInfo dataInfo natInfo setInfo p fuel vl₁ vl₂ = true →
      VarLayoutPermEquiv phaseInfo dataInfo natInfo setInfo p vl₁ vl₂
  | 0, _, _, h => by cases h
  | _ + 1, .scalar sr₁, .scalar sr₂, h => by
    unfold VarLayoutPermEquiv
    exact decide_eq_true_eq.mp h
  | n + 1, .map es₁, .map es₂, h => by
    unfold varLayoutPermEquivAux at h
    unfold VarLayoutPermEquiv
    simp only [Bool.and_eq_true] at h
    constructor
    · intro e₁ he₁
      obtain ⟨e₂, he₂, hm⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.1 e₁ he₁)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      exact ⟨e₂, he₂, hm.1, varLayoutPermEquivAux_sound hm.2⟩
    · intro e₂ he₂
      obtain ⟨e₁, he₁, hm⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 e₂ he₂)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      exact ⟨e₁, he₁, hm.1, varLayoutPermEquivAux_sound hm.2⟩
  | _ + 1, .scalar _, .map _, h => by cases h
  | _ + 1, .map _, .scalar _, h => by cases h

theorem varLayoutPermEquiv_sound {d PCount DCount NCount SCount : Nat} {sizes : Fin d → Nat}
    {phaseInfo : Fin PCount → Option (KeyTag sizes)}
    {dataInfo : Fin DCount → Option (KeyTag sizes)}
    {natInfo : Fin NCount → Option (KeyTag sizes)}
    {setInfo : Fin SCount → Option (KeyTag sizes)}
    {p : GroupPerm sizes}
    {vl₁ vl₂ : VarLayout sizes PCount DCount NCount SCount}
    (h : varLayoutPermEquiv phaseInfo dataInfo natInfo setInfo p vl₁ vl₂ = true) :
    VarLayoutPermEquiv phaseInfo dataInfo natInfo setInfo p vl₁ vl₂ :=
  varLayoutPermEquivAux_sound h

/-- Compact slot-indexed monotone guard descriptor referencing lowered
    `EquivRule` expression/formula/set-predicate tables by `Nat` ID. -/
inductive SymMonoGuard (SCount : Nat) where
  | truth
  | mem (l : Fin SCount) (exprId : Nat)
  | some (l : Fin SCount) (formId : Nat)
  | subset (setPredId : Nat) (l : Fin SCount)
  | cardGe (l : Fin SCount) (formId : Nat) (k : Nat)
  | conj (a b : SymMonoGuard SCount)
  | disj (a b : SymMonoGuard SCount)
  deriving DecidableEq

def permSymMonoGuard {SCount : Nat} (pS : Fin SCount → Fin SCount) :
    SymMonoGuard SCount → SymMonoGuard SCount
  | .truth => .truth
  | .mem l eid => .mem (pS l) eid
  | .some l fid => .some (pS l) fid
  | .subset spid l => .subset spid (pS l)
  | .cardGe l fid k => .cardGe (pS l) fid k
  | .conj a b => .conj (permSymMonoGuard pS a) (permSymMonoGuard pS b)
  | .disj a b => .disj (permSymMonoGuard pS a) (permSymMonoGuard pS b)

theorem permSymMonoGuard_id {SCount : Nat} (g : SymMonoGuard SCount) :
    permSymMonoGuard id g = g := by
  induction g with
  | truth | mem _ _ | some _ _ | subset _ _ | cardGe _ _ _ => rfl
  | conj _ _ iha ihb => simp [permSymMonoGuard, iha, ihb]
  | disj _ _ iha ihb => simp [permSymMonoGuard, iha, ihb]

theorem permSymMonoGuard_comp {SCount : Nat} (f g : Fin SCount → Fin SCount) (m : SymMonoGuard SCount) :
    permSymMonoGuard (fun x => g (f x)) m = permSymMonoGuard g (permSymMonoGuard f m) := by
  induction m with
  | truth | mem _ _ | some _ _ | subset _ _ | cardGe _ _ _ => rfl
  | conj _ _ iha ihb => simp [permSymMonoGuard, iha, ihb]
  | disj _ _ iha ihb => simp [permSymMonoGuard, iha, ihb]

/- Computable check that `a` and `b` denote the exact same value on every
   stuttering step `(s, s)` (identical modulo `primeVar` vs `var`). -/
mutual
def exprStutterEq {d : Nat} {V : Type} [DecidableEq V] : Expr d V → Expr d V → Bool
  | .err, .err => true
  | .atom i₁, .atom i₂ => decide (i₁ = i₂)
  | .var v₁, .var v₂ => decide (v₁ = v₂)
  | .primeVar v₁, .var v₂ => decide (v₁ = v₂)
  | .var v₁, .primeVar v₂ => decide (v₁ = v₂)
  | .primeVar v₁, .primeVar v₂ => decide (v₁ = v₂)
  | .localVar i₁, .localVar i₂ => decide (i₁ = i₂)
  | .groupSet m₁, .groupSet m₂ => finAll d (fun g => decide (m₁ g = m₂ g))
  | .seqLit xs₁, .seqLit xs₂ => exprListStutterEq xs₁ xs₂
  | .setEnum xs₁, .setEnum xs₂ => exprListStutterEq xs₁ xs₂
  | .recLit fs₁, .recLit fs₂ => recFieldsStutterEq fs₁ fs₂
  | .fnApp f₁ a₁, .fnApp f₂ a₂ => exprStutterEq f₁ f₂ && exprStutterEq a₁ a₂
  | .domain f₁, .domain f₂ => exprStutterEq f₁ f₂
  | .cup a₁ b₁, .cup a₂ b₂ => exprStutterEq a₁ a₂ && exprStutterEq b₁ b₂
  | .cap a₁ b₁, .cap a₂ b₂ => exprStutterEq a₁ a₂ && exprStutterEq b₁ b₂
  | .setMinus a₁ b₁, .setMinus a₂ b₂ => exprStutterEq a₁ a₂ && exprStutterEq b₁ b₂
  | .card a₁, .card a₂ => exprStutterEq a₁ a₂
  | .len a₁, .len a₂ => exprStutterEq a₁ a₂
  | .head a₁, .head a₂ => exprStutterEq a₁ a₂
  | .tail a₁, .tail a₂ => exprStutterEq a₁ a₂
  | .atomOp i₁ xs₁, .atomOp i₂ xs₂ => decide (i₁ = i₂) && exprListStutterEq xs₁ xs₂
  | _, _ => false

def exprListStutterEq {d : Nat} {V : Type} [DecidableEq V] : List (Expr d V) → List (Expr d V) → Bool
  | [], [] => true
  | x :: xs, y :: ys => exprStutterEq x y && exprListStutterEq xs ys
  | _, _ => false

def recFieldsStutterEq {d : Nat} {V : Type} [DecidableEq V] : List (Nat × Expr d V) → List (Nat × Expr d V) → Bool
  | [], [] => true
  | (k₁, e₁) :: xs, (k₂, e₂) :: ys => decide (k₁ = k₂) && exprStutterEq e₁ e₂ && recFieldsStutterEq xs ys
  | _, _ => false
end

/-- Computable check that an `EquivRule.Form` holds on every stuttering step
    `(s, s)` (covers `Form.truth true`, `[A]_sub = A ∨ UNCHANGED sub`, and
    conjunctions/disjunctions containing `UNCHANGED` / `e' = e`). -/
def formStutterTrue {d : Nat} {V : Type} [DecidableEq V] : Form d V → Bool
  | .truth b => b
  | .conj a b => formStutterTrue a && formStutterTrue b
  | .disj a b => formStutterTrue a || formStutterTrue b
  | .eq a b => exprStutterEq a b
  | _ => false

def permEquivOk {d VarCount PCount PhaseCount DCount NCount SCount ActCount TauCount : Nat}
    {sizes : Fin d → Nat}
    (spec : SlotSpec PCount PhaseCount DCount NCount SCount ActCount TauCount)
    (phaseInfo : Fin PCount → Option (KeyTag sizes))
    (dataInfo : Fin DCount → Option (KeyTag sizes))
    (natInfo : Fin NCount → Option (KeyTag sizes))
    (setInfo : Fin SCount → Option (KeyTag sizes))
    (actInfo : Fin ActCount → Option (KeyTag sizes))
    (varLayout : Fin VarCount → VarLayout sizes PCount DCount NCount SCount)
    (phaseAtomId : Fin PCount → Fin PhaseCount → Option Nat)
    (actWitnessArity : Fin ActCount → Nat)
    (actFormId : Fin ActCount → Nat)
    (actMonoGuard : Fin ActCount → SymMonoGuard SCount)
    (tauGuardId : Fin TauCount → Nat)
    (tauMonoGuard : Fin TauCount → SymMonoGuard SCount)
    (tauCondId : Fin TauCount → Nat → Nat)
    (tauDataId : Fin TauCount → Fin DCount → Nat)
    (tauNatId : Fin TauCount → Fin NCount → Nat)
    (tauSetAddId : Fin TauCount → Fin SCount → Nat)
    (tauSetOtherId : Fin TauCount → Fin SCount → Nat)
    (obsSetElemId : Fin SCount → Nat)
    (p : GroupPerm sizes) : Bool :=
  let pP := permIdx phaseInfo p
  let pD := permIdx dataInfo p
  let pN := permIdx natInfo p
  let pS := permIdx setInfo p
  let pA := permIdx actInfo p
  let closedOk := infoClosedByPerm actInfo p && infoClosedByPerm actInfo p.inverse
  let layoutOk :=
    finAll VarCount fun v =>
      varLayoutPermEquiv phaseInfo dataInfo natInfo setInfo p (varLayout v) (varLayout v)
  let slotOk :=
    finAll PCount (fun i => finAll PhaseCount (fun ph =>
      decide (phaseAtomId (pP i) ph = phaseAtomId i ph) &&
      decide (spec.phaseRank (pP i) ph = spec.phaseRank i ph) &&
      decide (spec.obsPhaseClass (pP i) ph = spec.obsPhaseClass i ph) &&
      decide (spec.consPhaseClass (pP i) ph = spec.consPhaseClass i ph) &&
      decide (spec.actConsPhaseClass (pP i) ph = spec.actConsPhaseClass i ph) &&
      decide (spec.actSafePhaseClass (pP i) ph = spec.actSafePhaseClass i ph))) &&
    finAll DCount (fun j =>
      decide (spec.obsData (pD j) = spec.obsData j) &&
      decide (spec.consData (pD j) = spec.consData j) &&
      decide (spec.actConsData (pD j) = spec.actConsData j) &&
      decide (spec.actSafeData (pD j) = spec.actSafeData j)) &&
    finAll NCount (fun k =>
      decide (spec.natMeasureKind (pN k) = spec.natMeasureKind k) &&
      decide (spec.obsNat (pN k) = spec.obsNat k) &&
      decide (spec.consNat (pN k) = spec.consNat k) &&
      decide (spec.actConsNat (pN k) = spec.actConsNat k) &&
      decide (spec.actSafeNat (pN k) = spec.actSafeNat k)) &&
    finAll SCount (fun l =>
      decide (spec.obsSet (pS l) = spec.obsSet l) &&
      decide (spec.antiMonoObsSet (pS l) = spec.antiMonoObsSet l) &&
      decide (obsSetElemId (pS l) = obsSetElemId l) &&
      decide (spec.consSet (pS l) = spec.consSet l) &&
      decide (spec.actConsSet (pS l) = spec.actConsSet l) &&
      decide (spec.actSafeSet (pS l) = spec.actSafeSet l))
  let actOk :=
    finAll ActCount fun a =>
      let a' := pA a
      decide (decide (a'.val < TauCount) = decide (a.val < TauCount)) &&
      decide (actWitnessArity a' = actWitnessArity a) &&
      decide (actFormId a' = actFormId a) &&
      decide (permSymMonoGuard pS (actMonoGuard a) = actMonoGuard a') &&
      finAll PCount (fun i =>
        decide (spec.readsPhase a' (pP i) = spec.readsPhase a i) &&
        decide (spec.writesPhase a' (pP i) = spec.writesPhase a i) &&
        decide (spec.guardPhase a' (pP i) = spec.guardPhase a i) &&
        finAll PhaseCount (fun ph => decide (spec.guardPhaseAllow a' (pP i) ph = spec.guardPhaseAllow a i ph))) &&
      finAll DCount (fun j =>
        decide (spec.readsData a' (pD j) = spec.readsData a j) &&
        decide (spec.writesData a' (pD j) = spec.writesData a j)) &&
      finAll NCount (fun k =>
        decide (spec.readsNat a' (pN k) = spec.readsNat a k) &&
        decide (spec.writesNat a' (pN k) = spec.writesNat a k) &&
        decide (spec.guardNatLo a' (pN k) = spec.guardNatLo a k) &&
        decide (spec.guardNatHi a' (pN k) = spec.guardNatHi a k)) &&
      finAll SCount (fun l =>
        decide (spec.readsSet a' (pS l) = spec.readsSet a l) &&
        decide (spec.monoReadsSet a' (pS l) = spec.monoReadsSet a l) &&
        decide (spec.setOp a' (pS l) = spec.setOp a l))
  let tauOk :=
    finAll TauCount fun t =>
      let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt spec.tauLe⟩
      if h : (pA ta).val < TauCount then
        let t' : Fin TauCount := ⟨(pA ta).val, h⟩
        decide (tauGuardId t' = tauGuardId t) &&
        decide (permSymMonoGuard pS (tauMonoGuard t) = tauMonoGuard t') &&
        finAll PCount (fun i =>
          decide (spec.tauPhaseExpr t' (pP i) = spec.tauPhaseExpr t i) &&
          (spec.tauPhaseExpr t i).allCondIds (fun cid => decide (tauCondId t' cid = tauCondId t cid))) &&
        finAll DCount (fun j =>
          if spec.writesData ta j then decide (tauDataId t' (pD j) = tauDataId t j) else true) &&
        finAll NCount (fun k =>
          decide (spec.tauNatOp t' (pN k) = spec.tauNatOp t k) &&
          if spec.writesNat ta k then
            match spec.tauNatOp t k with
            | .other => decide (tauNatId t' (pN k) = tauNatId t k)
            | _ => true
          else true) &&
        finAll SCount (fun l =>
          match spec.setOp ta l with
          | .keep => true
          | .union => decide (tauSetAddId t' (pS l) = tauSetAddId t l)
          | .other => decide (tauSetOtherId t' (pS l) = tauSetOtherId t l))
      else false
  closedOk && layoutOk && slotOk && actOk && tauOk

def phaseExprTargetsValid {PCount PhaseCount : Nat}
    (phaseAtomId : Fin PCount → Fin PhaseCount → Option Nat)
    (i : Fin PCount) : PhaseExpr PhaseCount → Bool
  | .const ph => (phaseAtomId i ph).isSome
  | .ite _ yes no => phaseExprTargetsValid phaseAtomId i yes && phaseExprTargetsValid phaseAtomId i no

def phaseSlotsValidOk {PCount PhaseCount DCount NCount SCount ActCount TauCount : Nat}
    (spec : SlotSpec PCount PhaseCount DCount NCount SCount ActCount TauCount)
    (phaseAtomId : Fin PCount → Fin PhaseCount → Option Nat) : Bool :=
  finAll PCount (fun i => (phaseAtomId i spec.defaultPhase).isSome) &&
  finAll TauCount (fun t =>
    let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt spec.tauLe⟩
    finAll PCount (fun i =>
      if spec.writesPhase ta i then phaseExprTargetsValid phaseAtomId i (spec.tauPhaseExpr t i) else true))

def allGensEquiv {d VarCount PCount PhaseCount DCount NCount SCount ActCount TauCount : Nat}
    {sizes : Fin d → Nat}
    (spec : SlotSpec PCount PhaseCount DCount NCount SCount ActCount TauCount)
    (gens : List (FinPerm sizes))
    (phaseInfo : Fin PCount → Option (KeyTag sizes))
    (dataInfo : Fin DCount → Option (KeyTag sizes))
    (natInfo : Fin NCount → Option (KeyTag sizes))
    (setInfo : Fin SCount → Option (KeyTag sizes))
    (actInfo : Fin ActCount → Option (KeyTag sizes))
    (varLayout : Fin VarCount → VarLayout sizes PCount DCount NCount SCount)
    (phaseAtomId : Fin PCount → Fin PhaseCount → Option Nat)
    (actWitnessArity : Fin ActCount → Nat)
    (actFormId : Fin ActCount → Nat)
    (actMonoGuard : Fin ActCount → SymMonoGuard SCount)
    (tauGuardId : Fin TauCount → Nat)
    (tauMonoGuard : Fin TauCount → SymMonoGuard SCount)
    (tauCondId : Fin TauCount → Nat → Nat)
    (tauDataId : Fin TauCount → Fin DCount → Nat)
    (tauNatId : Fin TauCount → Fin NCount → Nat)
    (tauSetAddId : Fin TauCount → Fin SCount → Nat)
    (tauSetOtherId : Fin TauCount → Fin SCount → Nat)
    (obsSetElemId : Fin SCount → Nat) : Bool :=
  gens.all fun fp =>
    if h : fp.isValid = true then
      permEquivOk spec phaseInfo dataInfo natInfo setInfo actInfo varLayout phaseAtomId
        actWitnessArity actFormId actMonoGuard tauGuardId tauMonoGuard tauCondId
        tauDataId tauNatId tauSetAddId tauSetOtherId obsSetElemId (fp.toGroupPerm h)
    else false

/- ===========================================================================
   4. `Int`-Scalarset Sort-Safety Checker (`checkConfluenceSymModelSorts`)
   =========================================================================== -/

def checkSymMonoGuardSort {d SCount : Nat} {V : Type}
    (groupIsInt : Fin d → Bool) (atomPos : Nat → Option Nat) (varSort : V → SortTy d)
    (monoExprs : Nat → EquivRule.Expr d V)
    (monoForms : Nat → EquivRule.Form d V)
    (monoSetPreds : Nat → EquivRule.SetPred d V)
    (setElemSort : Fin SCount → SortTy d)
    (env : List (SortTy d)) : SymMonoGuard SCount → Bool
  | .truth => true
  | .mem _ eid => (checkExprSortRec groupIsInt atomPos varSort none env (monoExprs eid)).isSome
  | .some l fid => checkFormSort groupIsInt atomPos varSort (setElemSort l :: env) (monoForms fid)
  | .subset spid _ => (checkSetPredSortRec groupIsInt atomPos varSort none env (monoSetPreds spid)).isSome
  | .cardGe l fid _ => checkFormSort groupIsInt atomPos varSort (setElemSort l :: env) (monoForms fid)
  | .conj a b =>
    checkSymMonoGuardSort groupIsInt atomPos varSort monoExprs monoForms monoSetPreds setElemSort env a &&
    checkSymMonoGuardSort groupIsInt atomPos varSort monoExprs monoForms monoSetPreds setElemSort env b
  | .disj a b =>
    checkSymMonoGuardSort groupIsInt atomPos varSort monoExprs monoForms monoSetPreds setElemSort env a &&
    checkSymMonoGuardSort groupIsInt atomPos varSort monoExprs monoForms monoSetPreds setElemSort env b

def keySortsOf {d : Nat} {sizes : Fin d → Nat} (tag : Option (KeyTag sizes)) : List (SortTy d) :=
  match tag with
  | none => []
  | some (_, ks) => ks.map (fun k => SortTy.key k.1)

def checkConfluenceSymModelSorts {d VarCount PCount PhaseCount DCount NCount SCount ActCount TauCount : Nat}
    {sizes : Fin d → Nat}
    (groupIsInt : Fin d → Bool) (atomPos : Nat → Option Nat)
    (varSort : Fin VarCount → SortTy d)
    (consts : List (ConstVal sizes))
    (spec : SlotSpec PCount PhaseCount DCount NCount SCount ActCount TauCount)
    (setInfo : Fin SCount → Option (KeyTag sizes))
    (actInfo : Fin ActCount → Option (KeyTag sizes))
    (setElemSort : Fin SCount → SortTy d)
    (actWitnessSorts : Fin ActCount → List (SortTy d))
    (initForm obsForm initObsForm constraintForm actionConstraintForm actionObsForm :
      EquivRule.Form d (Fin VarCount ⊕ Fin consts.length))
    (actFormId : Fin ActCount → Nat)
    (actForms : Nat → EquivRule.Form d (Fin VarCount ⊕ Fin consts.length))
    (actMonoGuard : Fin ActCount → SymMonoGuard SCount)
    (tauGuardId : Fin TauCount → Nat)
    (tauGuardForms : Nat → EquivRule.Form d (Fin VarCount ⊕ Fin consts.length))
    (tauMonoGuard : Fin TauCount → SymMonoGuard SCount)
    (tauCondId : Fin TauCount → Nat → Nat)
    (tauCondForms : Nat → EquivRule.Form d (Fin VarCount ⊕ Fin consts.length))
    (tauDataId : Fin TauCount → Fin DCount → Nat)
    (tauDataExprs : Nat → EquivRule.Expr d (Fin VarCount ⊕ Fin consts.length))
    (tauNatId : Fin TauCount → Fin NCount → Nat)
    (tauNatExprs : Nat → EquivRule.Expr d (Fin VarCount ⊕ Fin consts.length))
    (tauSetAddId : Fin TauCount → Fin SCount → Nat)
    (tauSetAddExprs : Nat → EquivRule.Expr d (Fin VarCount ⊕ Fin consts.length))
    (tauSetOtherId : Fin TauCount → Fin SCount → Nat)
    (tauSetOtherExprs : Nat → EquivRule.Expr d (Fin VarCount ⊕ Fin consts.length))
    (monoExprs : Nat → EquivRule.Expr d (Fin VarCount ⊕ Fin consts.length))
    (monoForms : Nat → EquivRule.Form d (Fin VarCount ⊕ Fin consts.length))
    (monoSetPreds : Nat → EquivRule.SetPred d (Fin VarCount ⊕ Fin consts.length))
    (obsSetElemId : Fin SCount → Nat)
    (obsSetElemForms : Nat → EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)) : Bool :=
  let extSort := extVarSort groupIsInt varSort consts
  consts.all (fun c => !(constValSort groupIsInt c).isTop) &&
  checkFormSort groupIsInt atomPos extSort [] initForm &&
  checkFormSort groupIsInt atomPos extSort [] obsForm &&
  checkFormSort groupIsInt atomPos extSort [] initObsForm &&
  checkFormSort groupIsInt atomPos extSort [] constraintForm &&
  checkFormSort groupIsInt atomPos extSort [] actionConstraintForm &&
  checkFormSort groupIsInt atomPos extSort [] actionObsForm &&
  finAll ActCount (fun a =>
    let env := actWitnessSorts a ++ keySortsOf (actInfo a)
    checkFormSort groupIsInt atomPos extSort env (actForms (actFormId a)) &&
    checkSymMonoGuardSort groupIsInt atomPos extSort monoExprs monoForms monoSetPreds setElemSort env (actMonoGuard a)) &&
  finAll TauCount (fun t =>
    let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt spec.tauLe⟩
    let env := keySortsOf (actInfo ta)
    checkFormSort groupIsInt atomPos extSort env (tauGuardForms (tauGuardId t)) &&
    checkSymMonoGuardSort groupIsInt atomPos extSort monoExprs monoForms monoSetPreds setElemSort env (tauMonoGuard t) &&
    finAll PCount (fun i =>
      if spec.writesPhase ta i then
        (spec.tauPhaseExpr t i).allCondIds (fun cid =>
          checkFormSort groupIsInt atomPos extSort env (tauCondForms (tauCondId t cid)))
      else true) &&
    finAll DCount (fun j =>
      if spec.writesData ta j then
        (checkExprSortRec groupIsInt atomPos extSort none env (tauDataExprs (tauDataId t j))).isSome
      else true) &&
    finAll NCount (fun k =>
      if spec.writesNat ta k then
        match spec.tauNatOp t k with
        | .other => (checkExprSortRec groupIsInt atomPos extSort none env (tauNatExprs (tauNatId t k))).isSome
        | _ => true
      else true) &&
    finAll SCount (fun l =>
      match spec.setOp ta l with
      | .keep => true
      | .union => (checkExprSortRec groupIsInt atomPos extSort none env (tauSetAddExprs (tauSetAddId t l))).isSome
      | .other => (checkExprSortRec groupIsInt atomPos extSort none env (tauSetOtherExprs (tauSetOtherId t l))).isSome)) &&
  finAll SCount (fun l =>
    if spec.antiMonoObsSet l then
      checkFormSort groupIsInt atomPos extSort (setElemSort l :: keySortsOf (setInfo l)) (obsSetElemForms (obsSetElemId l))
    else true)

/- ===========================================================================
   5. Concrete Composed Rule-IR Model (`ConfluenceSymRule.Model`)
   =========================================================================== -/

noncomputable section

/-- Set-valued subtype of `EquivRule.Val sizes A` so `SetVal.cup` and
    `SetVal.mem` satisfy set-union laws unconditionally without `Val.err`. -/
abbrev SetVal {d : Nat} (sizes : Fin d → Nat) (A : Type) [HasNatAtom A] :=
  { v : Val sizes A // Val.isSet v }

namespace SetVal
variable {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]

def empty : SetVal sizes A := ⟨Val.set [], Val.isSet_set []⟩

def cup (a b : SetVal sizes A) : SetVal sizes A := ⟨Val.cup a.1 b.1, Val.isSet_cup a.2 b.2⟩

def mem (x : Val sizes A) (s : SetVal sizes A) : Prop := Val.mem x s.1

def ofVal (v : Val sizes A) : SetVal sizes A :=
  open Classical in
  if h : Val.isSet v then ⟨v, h⟩ else empty

def rename (p : GroupPerm sizes) (s : SetVal sizes A) : SetVal sizes A :=
  ⟨renameVal p s.1, (Val.isSet_rename p s.1).mpr s.2⟩

theorem cup_comm (a b : SetVal sizes A) : cup a b = cup b a :=
  Subtype.ext (Val.cup_comm a.1 b.1)

theorem cup_assoc (a b c : SetVal sizes A) : cup (cup a b) c = cup a (cup b c) :=
  Subtype.ext (Val.cup_assoc a.1 b.1 c.1)

theorem mem_cup_left (x : Val sizes A) (a b : SetVal sizes A) (h : mem x a) : mem x (cup a b) :=
  (Val.mem_cup_iff a.2 b.2 x).mpr (Or.inl h)

theorem rename_empty (p : GroupPerm sizes) : rename p (empty (sizes := sizes) (A := A)) = empty := by
  apply Subtype.ext; change renameVal p (Val.set []) = Val.set []; rw [Val.rename_set]; rfl

theorem rename_identity (s : SetVal sizes A) : rename GroupPerm.identity s = s :=
  Subtype.ext (renameVal_identity s.1)

theorem rename_then (p q : GroupPerm sizes) (s : SetVal sizes A) :
    rename (p.then q) s = rename q (rename p s) :=
  Subtype.ext (renameVal_then p q s.1)

theorem rename_inverse (p : GroupPerm sizes) (s : SetVal sizes A) :
    rename p.inverse (rename p s) = s :=
  Subtype.ext (renameVal_inverse p s.1)

theorem rename_cup (p : GroupPerm sizes) (a b : SetVal sizes A) :
    rename p (cup a b) = cup (rename p a) (rename p b) :=
  Subtype.ext (Val.cup_rename p a.1 b.1).symm

theorem rename_ofVal (p : GroupPerm sizes) (v : Val sizes A) :
    rename p (ofVal v) = ofVal (renameVal p v) := by
  unfold ofVal
  by_cases h : Val.isSet v
  · have h' : Val.isSet (renameVal p v) := (Val.isSet_rename p v).mpr h
    simp only [h, h', ↓reduceDIte]; rfl
  · have h' : ¬ Val.isSet (renameVal p v) := fun hr => h ((Val.isSet_rename p v).mp hr)
    simp only [h, h', ↓reduceDIte]; exact rename_empty p

theorem mem_rename (p : GroupPerm sizes) (x : Val sizes A) (s : SetVal sizes A) :
    mem (renameVal p x) (rename p s) ↔ mem x s :=
  Val.mem_rename p x s.1

end SetVal

private theorem exprStutterEq_sound_aux {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [DecidableEq V] [HasNatAtom A] (ops : AtomOps A) (s : EquivRule.State V sizes A)
    (recFn : Val sizes A → Val sizes A) (env : Env sizes A) :
    (∀ a b : Expr d V, exprStutterEq a b = true →
      evalExprRec ops s s recFn env a = evalExprRec ops s s recFn env b) ∧
    (∀ xs ys : List (Expr d V), exprListStutterEq xs ys = true →
      evalExprListRec ops s s recFn env xs = evalExprListRec ops s s recFn env ys) ∧
    (∀ fs gs : List (Nat × Expr d V), recFieldsStutterEq fs gs = true →
      evalRecPairsRec ops s s recFn env fs = evalRecPairsRec ops s s recFn env gs) := by
  suffices h : ∀ n,
      (∀ a b : Expr d V, sizeOf a + sizeOf b ≤ n → exprStutterEq a b = true →
        evalExprRec ops s s recFn env a = evalExprRec ops s s recFn env b) ∧
      (∀ xs ys : List (Expr d V), sizeOf xs + sizeOf ys ≤ n → exprListStutterEq xs ys = true →
        evalExprListRec ops s s recFn env xs = evalExprListRec ops s s recFn env ys) ∧
      (∀ fs gs : List (Nat × Expr d V), sizeOf fs + sizeOf gs ≤ n → recFieldsStutterEq fs gs = true →
        evalRecPairsRec ops s s recFn env fs = evalRecPairsRec ops s s recFn env gs) from
    ⟨fun a b hab => (h (sizeOf a + sizeOf b)).1 a b (Nat.le_refl _) hab,
     fun xs ys hxy => (h (sizeOf xs + sizeOf ys)).2.1 xs ys (Nat.le_refl _) hxy,
     fun fs gs hfg => (h (sizeOf fs + sizeOf gs)).2.2 fs gs (Nat.le_refl _) hfg⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun a b hsz _ => by cases a <;> simp at hsz,
            fun xs ys hsz _ => by cases xs <;> simp at hsz,
            fun fs gs hsz _ => by cases fs <;> simp at hsz⟩
  | succ m ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro a b hsz heq
      unfold exprStutterEq at heq
      split at heq
      · rfl
      · simp only [decide_eq_true_eq] at heq; subst heq; rfl
      · simp only [decide_eq_true_eq] at heq; subst heq; rfl
      · simp only [decide_eq_true_eq] at heq; subst heq; rfl
      · simp only [decide_eq_true_eq] at heq; subst heq; rfl
      · simp only [decide_eq_true_eq] at heq; subst heq; rfl
      · simp only [decide_eq_true_eq] at heq; subst heq; rfl
      · have hm : _ = _ := funext fun g => decide_eq_true_eq.mp (finAll_eq_true heq g)
        rw [hm]
      · exact congrArg Val.seq (ih.2.1 _ _ (by simp at hsz; omega) heq)
      · exact congrArg Val.set (ih.2.1 _ _ (by simp at hsz; omega) heq)
      · exact congrArg Val.fn (ih.2.2 _ _ (by simp at hsz; omega) heq)
      · simp only [Bool.and_eq_true] at heq
        have h1 := ih.1 _ _ (by simp at hsz; omega) heq.1
        have h2 := ih.1 _ _ (by simp at hsz; omega) heq.2
        simp only [evalExprRec, h1, h2]
      · exact congrArg Val.domain (ih.1 _ _ (by simp at hsz; omega) heq)
      · simp only [Bool.and_eq_true] at heq
        have h1 := ih.1 _ _ (by simp at hsz; omega) heq.1
        have h2 := ih.1 _ _ (by simp at hsz; omega) heq.2
        simp only [evalExprRec, h1, h2]
      · simp only [Bool.and_eq_true] at heq
        have h1 := ih.1 _ _ (by simp at hsz; omega) heq.1
        have h2 := ih.1 _ _ (by simp at hsz; omega) heq.2
        simp only [evalExprRec, h1, h2]
      · simp only [Bool.and_eq_true] at heq
        have h1 := ih.1 _ _ (by simp at hsz; omega) heq.1
        have h2 := ih.1 _ _ (by simp at hsz; omega) heq.2
        simp only [evalExprRec, h1, h2]
      · exact congrArg (fun v => match Val.card v with | some n => (Val.atom (HasNatAtom.natAtom n) : Val sizes A) | none => Val.err)
          (ih.1 _ _ (by simp at hsz; omega) heq)
      · exact congrArg Val.len (ih.1 _ _ (by simp at hsz; omega) heq)
      · exact congrArg Val.head (ih.1 _ _ (by simp at hsz; omega) heq)
      · exact congrArg Val.tail (ih.1 _ _ (by simp at hsz; omega) heq)
      · rename_i i1 xs1 i2 xs2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
        rcases heq with ⟨rfl, hxs⟩
        have hvs := ih.2.1 _ _ (by simp at hsz; omega) hxs
        simp only [evalExprRec, hvs]
      · cases heq
    · intro xs ys hsz heq
      match xs, ys with
      | [], [] => rfl
      | x :: xs', y :: ys' =>
        simp only [exprListStutterEq, Bool.and_eq_true] at heq
        have h1 := ih.1 _ _ (by simp at hsz; omega) heq.1
        have h2 := ih.2.1 _ _ (by simp at hsz; omega) heq.2
        simp only [evalExprListRec, h1, h2]
      | [], _ :: _ | _ :: _, [] => cases heq
    · intro fs gs hsz heq
      match fs, gs with
      | [], [] => rfl
      | (k1, e1) :: rest1, (k2, e2) :: rest2 =>
        simp only [recFieldsStutterEq, Bool.and_eq_true, decide_eq_true_eq] at heq
        rcases heq with ⟨⟨rfl, he⟩, hr⟩
        have h1 := ih.1 _ _ (by simp at hsz; omega) he
        have h2 := ih.2.2 _ _ (by simp at hsz; omega) hr
        simp only [evalRecPairsRec, h1, h2]
      | [], _ :: _ | _ :: _, [] => cases heq

theorem formStutterTrue_sound {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [DecidableEq V] [HasNatAtom A] (ops : AtomOps A) (s : EquivRule.State V sizes A)
    (f : Form d V) (h : formStutterTrue f = true) : evalForm ops s s emptyEnv f := by
  match f with
  | .truth true => simp [evalForm, evalFormRec]
  | .truth false => cases h
  | .conj a b =>
    simp only [formStutterTrue, Bool.and_eq_true] at h
    exact ⟨formStutterTrue_sound ops s a h.1, formStutterTrue_sound ops s b h.2⟩
  | .disj a b =>
    simp only [formStutterTrue, Bool.or_eq_true] at h
    exact h.elim (fun ha => Or.inl (formStutterTrue_sound ops s a ha)) (fun hb => Or.inr (formStutterTrue_sound ops s b hb))
  | .eq a b =>
    exact (exprStutterEq_sound_aux ops s (fun _ => Val.err) emptyEnv).1 a b h
  | .ofExpr _ | .mem _ _ | .subsetEq _ _ | .isFiniteSet _ | .isABag _ | .bagIn _ _ | .sqSubseteq _ _
  | .neg _ | .impl _ _ | .iff _ _ | .ite _ _ _ | .letBind _ _ | .all _ _ | .some _ _ | .atomRel _ _ =>
    cases h
termination_by sizeOf f

def MapKey.toVal {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) : MapKey sizes → Val sizes A
  | .key k => Val.key k
  | .atom a => Val.atom (a.eval ops)

theorem MapKey.toVal_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (p : GroupPerm sizes) (mk : MapKey sizes) :
    (mk.rename p).toVal ops = renameVal p (mk.toVal ops) := by
  cases mk with
  | key k => exact (Val.rename_key p k).symm
  | atom a => exact (Val.rename_atom p (a.eval ops)).symm

def envOfKeys {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] :
    List (Key sizes) → Env sizes A
  | [] => emptyEnv
  | k :: ks => push (envOfKeys ks) (Val.key k)

theorem renameEnv_envOfKeys {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (ks : List (Key sizes)) :
    renameEnv p (envOfKeys (A := A) ks) = envOfKeys (A := A) (ks.map p.toFun) := by
  induction ks with
  | nil => exact renameEnv_empty (A := A) p
  | cons k rest ih =>
    simp only [envOfKeys, List.map_cons, renameEnv_push, ih, Val.rename_key]

def pushList {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (base : Env sizes A) : List (Val sizes A) → Env sizes A
  | [] => base
  | v :: vs => push (pushList base vs) v

theorem renameEnv_pushList {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (base : Env sizes A) (vs : List (Val sizes A)) :
    renameEnv p (pushList base vs) = pushList (renameEnv p base) (vs.map (renameVal p)) := by
  induction vs with
  | nil => rfl
  | cons v rest ih => simp only [pushList, List.map_cons, renameEnv_push, ih]

def valNat {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (v : Val sizes A) : Nat :=
  match valInt ops v with
  | some i => i.toNat
  | none => 0

theorem valNat_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (ops : AtomOps A) (v : Val sizes A) :
    valNat ops (renameVal p v) = valNat ops v := by
  simp only [valNat, valInt_rename]

abbrev SlotState {d : Nat} (sizes : Fin d → Nat) (A : Type) [HasNatAtom A]
    (PCount PhaseCount DCount NCount SCount : Nat) :=
  ConfluenceRule.State (Val sizes A) (SetVal sizes A) PCount PhaseCount DCount NCount SCount

structure Model (d : Nat) (sizes : Fin d → Nat) (VarCount : Nat) (A : Type) [HasNatAtom A]
    (consts : List (ConstVal sizes))
    (PCount PhaseCount DCount NCount SCount ActCount TauCount : Nat) where
  spec : SlotSpec PCount PhaseCount DCount NCount SCount ActCount TauCount
  ops : AtomOps A
  gens : List (FinPerm sizes)
  phaseInfo : Fin PCount → Option (KeyTag sizes)
  dataInfo : Fin DCount → Option (KeyTag sizes)
  natInfo : Fin NCount → Option (KeyTag sizes)
  setInfo : Fin SCount → Option (KeyTag sizes)
  actInfo : Fin ActCount → Option (KeyTag sizes)
  varLayout : Fin VarCount → VarLayout sizes PCount DCount NCount SCount
  phaseAtomId : Fin PCount → Fin PhaseCount → Option Nat
  initForm : EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  obsForm : EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  initObsForm : EquivRule.Form d (Fin VarCount ⊕ Fin consts.length) := .truth true
  constraintForm : EquivRule.Form d (Fin VarCount ⊕ Fin consts.length) := .truth true
  actionConstraintForm : EquivRule.Form d (Fin VarCount ⊕ Fin consts.length) := .truth true
  actionObsForm : EquivRule.Form d (Fin VarCount ⊕ Fin consts.length) := .truth true
  actWitnessArity : Fin ActCount → Nat
  actFormId : Fin ActCount → Nat
  actForms : Nat → EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  actMonoGuard : Fin ActCount → SymMonoGuard SCount
  tauGuardId : Fin TauCount → Nat
  tauGuardForms : Nat → EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  tauMonoGuard : Fin TauCount → SymMonoGuard SCount
  tauCondId : Fin TauCount → Nat → Nat
  tauCondForms : Nat → EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  tauDataId : Fin TauCount → Fin DCount → Nat
  tauDataExprs : Nat → EquivRule.Expr d (Fin VarCount ⊕ Fin consts.length)
  tauNatId : Fin TauCount → Fin NCount → Nat
  tauNatExprs : Nat → EquivRule.Expr d (Fin VarCount ⊕ Fin consts.length)
  tauSetAddId : Fin TauCount → Fin SCount → Nat
  tauSetAddExprs : Nat → EquivRule.Expr d (Fin VarCount ⊕ Fin consts.length)
  tauSetOtherId : Fin TauCount → Fin SCount → Nat
  tauSetOtherExprs : Nat → EquivRule.Expr d (Fin VarCount ⊕ Fin consts.length)
  monoExprs : Nat → EquivRule.Expr d (Fin VarCount ⊕ Fin consts.length)
  monoForms : Nat → EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  monoSetPreds : Nat → EquivRule.SetPred d (Fin VarCount ⊕ Fin consts.length)
  obsSetElemId : Fin SCount → Nat
  obsSetElemForms : Nat → EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  gensValid : generatorsValid consts gens = true
  infosUnique :
    (infoUnique phaseInfo && infoUnique dataInfo && infoUnique natInfo && infoUnique setInfo && infoUnique actInfo) = true
  slotsSortComplete :
    (infoAllSortKeys phaseInfo && infoAllSortKeys dataInfo && infoAllSortKeys natInfo && infoAllSortKeys setInfo) = true
  phaseSlotsValid : phaseSlotsValidOk spec phaseAtomId = true
  actionFormsStutterOk : (formStutterTrue actionConstraintForm && formStutterTrue actionObsForm) = true
  gensEquiv :
    allGensEquiv spec gens phaseInfo dataInfo natInfo setInfo actInfo varLayout phaseAtomId
      actWitnessArity actFormId actMonoGuard tauGuardId tauMonoGuard tauCondId
      tauDataId tauNatId tauSetAddId tauSetOtherId obsSetElemId = true

namespace Model
variable {d : Nat} {sizes : Fin d → Nat} {VarCount : Nat} {A : Type} [HasNatAtom A]
  {consts : List (ConstVal sizes)} {PCount PhaseCount DCount NCount SCount ActCount TauCount : Nat}
  (m : Model d sizes VarCount A consts PCount PhaseCount DCount NCount SCount ActCount TauCount)

def tauAct (t : Fin TauCount) : Fin ActCount :=
  ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.spec.tauLe⟩

def actKeys (a : Fin ActCount) : List (Key sizes) :=
  match m.actInfo a with
  | none => []
  | some tag => tag.2

def setKeys (l : Fin SCount) : List (Key sizes) :=
  match m.setInfo l with
  | none => []
  | some tag => tag.2

def phaseValid (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) : Prop :=
  ∀ i : Fin PCount, (m.phaseAtomId i (s.1 i)).isSome = true

def evalSlotRef (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    SlotRef PCount DCount NCount SCount → Val sizes A
  | .phase i =>
    match m.phaseAtomId i (s.1 i) with
    | some aid => Val.atom (m.ops.atomVal aid)
    | none => Val.err
  | .data j => s.2.1 j
  | .nat k => Val.atom (m.ops.intAtom (Int.ofNat (s.2.2.1 k)))
  | .set l => (s.2.2.2 l).1

def embedLayout (s : SlotState sizes A PCount PhaseCount DCount NCount SCount)
    (vl : VarLayout sizes PCount DCount NCount SCount) : Val sizes A :=
  match vl with
  | .scalar sr => m.evalSlotRef s sr
  | .map entries => Val.fn (entries.attach.map fun ⟨kv, _⟩ => (kv.1.toVal m.ops, embedLayout s kv.2))
termination_by sizeOf vl
decreasing_by
  rename_i hmem
  have hlt := List.sizeOf_lt_of_mem hmem
  cases kv; simp_all; omega

def embedState (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    EquivRule.State (Fin VarCount ⊕ Fin consts.length) sizes A
  | .inl v => m.embedLayout s (m.varLayout v)
  | .inr c => ConstVal.toVal m.ops consts[c]

def evalSymMonoGuard (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) (env : Env sizes A) :
    SymMonoGuard SCount → MonoGuard (Val sizes A) SCount
  | .truth => .truth
  | .mem l eid => .mem l (evalExpr m.ops (m.embedState s) (m.embedState s) env (m.monoExprs eid))
  | .some l fid => .nonempty l (fun x => evalForm m.ops (m.embedState s) (m.embedState s) (push env x) (m.monoForms fid))
  | .subset spid l => .allOf (fun x => evalSetPred m.ops (m.embedState s) (m.embedState s) env (m.monoSetPreds spid) x) l
  | .cardGe l fid k => .cardGe l (fun x => evalForm m.ops (m.embedState s) (m.embedState s) (push env x) (m.monoForms fid)) k
  | .conj a b => .conj (evalSymMonoGuard s env a) (evalSymMonoGuard s env b)
  | .disj a b => .disj (evalSymMonoGuard s env a) (evalSymMonoGuard s env b)

def classRep (vPhaseClass : Fin PCount → Fin PhaseCount → Nat) (i : Fin PCount) (cls : Nat) : Fin PhaseCount :=
  ((List.finRange PhaseCount).find? (fun ph => (m.phaseAtomId i ph).isSome && decide (vPhaseClass i ph = cls))).getD m.spec.defaultPhase

def reconstructViewState (vPhaseClass : Fin PCount → Fin PhaseCount → Nat)
    (v : ViewTuple (Val sizes A) (SetVal sizes A) PCount DCount NCount SCount) :
    SlotState sizes A PCount PhaseCount DCount NCount SCount :=
  (fun i => m.classRep vPhaseClass i (v.1 i), v.2.1, v.2.2.1, v.2.2.2)

def toSlotModel :
    SlotModel (Val sizes A) (SetVal sizes A) (Val sizes A)
      (SlotState sizes A PCount PhaseCount DCount NCount SCount × List (Val sizes A))
      PCount PhaseCount DCount NCount SCount ActCount TauCount where
  toSlotSpec := m.spec
  defaultVal := Val.err
  defaultSet := SetVal.empty
  setCup := SetVal.cup
  setMem := SetVal.mem
  setCup_comm := SetVal.cup_comm
  setCup_assoc := SetVal.cup_assoc
  setMem_cup_left := SetVal.mem_cup_left
  initial s := m.phaseValid s ∧ evalForm m.ops (m.embedState s) (m.embedState s) emptyEnv m.initForm
  tauGuard t ms :=
    evalForm m.ops (m.embedState ms) (m.embedState ms)
      (envOfKeys (m.actKeys (m.tauAct t))) (m.tauGuardForms (m.tauGuardId t))
  tauMonoGuard t ms :=
    m.evalSymMonoGuard ms (envOfKeys (m.actKeys (m.tauAct t))) (m.tauMonoGuard t)
  tauCond t cid ms :=
    evalForm m.ops (m.embedState ms) (m.embedState ms)
      (envOfKeys (m.actKeys (m.tauAct t))) (m.tauCondForms (m.tauCondId t cid))
  tauData t ms j :=
    evalExpr m.ops (m.embedState ms) (m.embedState ms)
      (envOfKeys (m.actKeys (m.tauAct t))) (m.tauDataExprs (m.tauDataId t j))
  tauNatOther t ms k :=
    valNat m.ops (evalExpr m.ops (m.embedState ms) (m.embedState ms)
      (envOfKeys (m.actKeys (m.tauAct t))) (m.tauNatExprs (m.tauNatId t k)))
  tauSetAdd t ms l :=
    SetVal.ofVal (evalExpr m.ops (m.embedState ms) (m.embedState ms)
      (envOfKeys (m.actKeys (m.tauAct t))) (m.tauSetAddExprs (m.tauSetAddId t l)))
  tauSetOther t ms l :=
    SetVal.ofVal (evalExpr m.ops (m.embedState ms) (m.embedState ms)
      (envOfKeys (m.actKeys (m.tauAct t))) (m.tauSetOtherExprs (m.tauSetOtherId t l)))
  actGuard a w ms :=
    m.phaseValid w.1 ∧
    w.2.length = m.actWitnessArity a ∧
    evalForm m.ops (m.embedState ms) (m.embedState w.1)
      (pushList (envOfKeys (m.actKeys a)) w.2) (m.actForms (m.actFormId a))
  actMonoGuard a w ms :=
    m.evalSymMonoGuard ms (pushList (envOfKeys (m.actKeys a)) w.2) (m.actMonoGuard a)
  actPhase _ w _ i := w.1.1 i
  actData _ w _ j := w.1.2.1 j
  actNat _ w _ k := w.1.2.2.1 k
  actSetAdd _ w _ l := w.1.2.2.2 l
  actSetOther _ w _ l := w.1.2.2.2 l
  observe v :=
    let rs := m.reconstructViewState m.spec.obsPhaseClass v
    evalForm m.ops (m.embedState rs) (m.embedState rs) emptyEnv m.obsForm
  observeSetElem l v x :=
    let rs := m.reconstructViewState m.spec.obsPhaseClass v
    evalForm m.ops (m.embedState rs) (m.embedState rs) (push (envOfKeys (m.setKeys l)) x) (m.obsSetElemForms (m.obsSetElemId l))
  initSafe s :=
    evalForm m.ops (m.embedState s) (m.embedState s) emptyEnv m.initObsForm
  constraintPred v :=
    let rs := m.reconstructViewState m.spec.consPhaseClass v
    evalForm m.ops (m.embedState rs) (m.embedState rs) emptyEnv m.constraintForm
  actionConstraintPred v1 v2 :=
    evalForm m.ops
      (m.embedState (m.reconstructViewState m.spec.actConsPhaseClass v1))
      (m.embedState (m.reconstructViewState m.spec.actConsPhaseClass v2))
      emptyEnv m.actionConstraintForm
  actionConstraint_refl _ :=
    formStutterTrue_sound m.ops _ m.actionConstraintForm (Bool.and_eq_true _ _ |>.mp m.actionFormsStutterOk).1
  actionSafePred v1 v2 :=
    evalForm m.ops
      (m.embedState (m.reconstructViewState m.spec.actSafePhaseClass v1))
      (m.embedState (m.reconstructViewState m.spec.actSafePhaseClass v2))
      emptyEnv m.actionObsForm
  actionSafe_refl _ :=
    formStutterTrue_sound m.ops _ m.actionObsForm (Bool.and_eq_true _ _ |>.mp m.actionFormsStutterOk).2

def renameSlotState (p : GroupPerm sizes) (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    SlotState sizes A PCount PhaseCount DCount NCount SCount :=
  ( fun i => s.1 (permIdx m.phaseInfo p.inverse i),
    fun j => renameVal p (s.2.1 (permIdx m.dataInfo p.inverse j)),
    fun k => s.2.2.1 (permIdx m.natInfo p.inverse k),
    fun l => SetVal.rename p (s.2.2.2 (permIdx m.setInfo p.inverse l)) )

private theorem phaseInfo_unique : infoUnique m.phaseInfo = true := by
  have h := m.infosUnique; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1
private theorem dataInfo_unique : infoUnique m.dataInfo = true := by
  have h := m.infosUnique; simp only [Bool.and_eq_true] at h; exact h.1.1.1.2
private theorem natInfo_unique : infoUnique m.natInfo = true := by
  have h := m.infosUnique; simp only [Bool.and_eq_true] at h; exact h.1.1.2
private theorem setInfo_unique : infoUnique m.setInfo = true := by
  have h := m.infosUnique; simp only [Bool.and_eq_true] at h; exact h.1.2
private theorem actInfo_unique : infoUnique m.actInfo = true := by
  have h := m.infosUnique; simp only [Bool.and_eq_true] at h; exact h.2
private theorem phaseInfo_sortComplete : infoAllSortKeys m.phaseInfo = true := by
  have h := m.slotsSortComplete; simp only [Bool.and_eq_true] at h; exact h.1.1.1
private theorem dataInfo_sortComplete : infoAllSortKeys m.dataInfo = true := by
  have h := m.slotsSortComplete; simp only [Bool.and_eq_true] at h; exact h.1.1.2
private theorem natInfo_sortComplete : infoAllSortKeys m.natInfo = true := by
  have h := m.slotsSortComplete; simp only [Bool.and_eq_true] at h; exact h.1.2
private theorem setInfo_sortComplete : infoAllSortKeys m.setInfo = true := by
  have h := m.slotsSortComplete; simp only [Bool.and_eq_true] at h; exact h.2

private theorem phase_cl (p : GroupPerm sizes) : InfoClosedTwoSided m.phaseInfo p :=
  infoAllSortKeys_closedTwoSided m.phaseInfo_sortComplete p
private theorem data_cl (p : GroupPerm sizes) : InfoClosedTwoSided m.dataInfo p :=
  infoAllSortKeys_closedTwoSided m.dataInfo_sortComplete p
private theorem nat_cl (p : GroupPerm sizes) : InfoClosedTwoSided m.natInfo p :=
  infoAllSortKeys_closedTwoSided m.natInfo_sortComplete p
private theorem set_cl (p : GroupPerm sizes) : InfoClosedTwoSided m.setInfo p :=
  infoAllSortKeys_closedTwoSided m.setInfo_sortComplete p

private theorem permSlotRef_identity (sr : SlotRef PCount DCount NCount SCount) :
    permSlotRef m.phaseInfo m.dataInfo m.natInfo m.setInfo GroupPerm.identity sr = sr := by
  cases sr with
  | phase i => exact congrArg SlotRef.phase (permIdx_identity m.phaseInfo_unique i)
  | data j => exact congrArg SlotRef.data (permIdx_identity m.dataInfo_unique j)
  | nat k => exact congrArg SlotRef.nat (permIdx_identity m.natInfo_unique k)
  | set l => exact congrArg SlotRef.set (permIdx_identity m.setInfo_unique l)

private theorem permSlotRef_then (p q : GroupPerm sizes) (sr : SlotRef PCount DCount NCount SCount) :
    permSlotRef m.phaseInfo m.dataInfo m.natInfo m.setInfo (p.then q) sr =
      permSlotRef m.phaseInfo m.dataInfo m.natInfo m.setInfo q
        (permSlotRef m.phaseInfo m.dataInfo m.natInfo m.setInfo p sr) := by
  cases sr with
  | phase i => exact congrArg SlotRef.phase (permIdx_then m.phaseInfo_unique (m.phase_cl p).1 (m.phase_cl q).1 i)
  | data j => exact congrArg SlotRef.data (permIdx_then m.dataInfo_unique (m.data_cl p).1 (m.data_cl q).1 j)
  | nat k => exact congrArg SlotRef.nat (permIdx_then m.natInfo_unique (m.nat_cl p).1 (m.nat_cl q).1 k)
  | set l => exact congrArg SlotRef.set (permIdx_then m.setInfo_unique (m.set_cl p).1 (m.set_cl q).1 l)

private theorem permSlotRef_inverse (p : GroupPerm sizes) (sr : SlotRef PCount DCount NCount SCount) :
    permSlotRef m.phaseInfo m.dataInfo m.natInfo m.setInfo p.inverse
      (permSlotRef m.phaseInfo m.dataInfo m.natInfo m.setInfo p sr) = sr := by
  cases sr with
  | phase i => exact congrArg SlotRef.phase (permIdx_inverse m.phaseInfo_unique (m.phase_cl p) i)
  | data j => exact congrArg SlotRef.data (permIdx_inverse m.dataInfo_unique (m.data_cl p) j)
  | nat k => exact congrArg SlotRef.nat (permIdx_inverse m.natInfo_unique (m.nat_cl p) k)
  | set l => exact congrArg SlotRef.set (permIdx_inverse m.setInfo_unique (m.set_cl p) l)

private theorem varLayoutPermEquiv_identity (vl : VarLayout sizes PCount DCount NCount SCount) :
    VarLayoutPermEquiv m.phaseInfo m.dataInfo m.natInfo m.setInfo GroupPerm.identity vl vl := by
  match vl with
  | .scalar sr =>
    unfold VarLayoutPermEquiv
    exact m.permSlotRef_identity sr
  | .map es =>
    unfold VarLayoutPermEquiv
    have hid : (GroupPerm.identity : GroupPerm sizes).inverse = GroupPerm.identity := GroupPerm.ext fun _ _ => rfl
    exact ⟨fun e he => ⟨e, he, (MapKey.rename_identity e.1).symm, varLayoutPermEquiv_identity e.2⟩,
           fun e he => ⟨e, he, by rw [hid]; exact (MapKey.rename_identity e.1).symm, varLayoutPermEquiv_identity e.2⟩⟩
termination_by sizeOf vl
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem he
    cases e; simp_all; omega

private theorem varLayoutPermEquiv_then {p q : GroupPerm sizes}
    {vl₁ vl₂ vl₃ : VarLayout sizes PCount DCount NCount SCount}
    (hp : VarLayoutPermEquiv m.phaseInfo m.dataInfo m.natInfo m.setInfo p vl₁ vl₂)
    (hq : VarLayoutPermEquiv m.phaseInfo m.dataInfo m.natInfo m.setInfo q vl₂ vl₃) :
    VarLayoutPermEquiv m.phaseInfo m.dataInfo m.natInfo m.setInfo (p.then q) vl₁ vl₃ := by
  match vl₁, vl₂, vl₃ with
  | .scalar sr₁, .scalar sr₂, .scalar sr₃ =>
    unfold VarLayoutPermEquiv at hp hq ⊢
    rw [m.permSlotRef_then p q sr₁, hp, hq]
  | .map es₁, .map es₂, .map es₃ =>
    unfold VarLayoutPermEquiv at hp hq ⊢
    have hinv : (p.then q).inverse = q.inverse.then p.inverse := GroupPerm.ext fun _ _ => rfl
    constructor
    · intro e₁ he₁
      obtain ⟨e₂, he₂, hmk12, hv12⟩ := hp.1 e₁ he₁
      obtain ⟨e₃, he₃, hmk23, hv23⟩ := hq.1 e₂ he₂
      exact ⟨e₃, he₃, hmk23.trans ((congrArg (MapKey.rename q) hmk12).trans (MapKey.rename_then p q e₁.1).symm),
        varLayoutPermEquiv_then hv12 hv23⟩
    · intro e₃ he₃
      obtain ⟨e₂, he₂, hmk32, hv23⟩ := hq.2 e₃ he₃
      obtain ⟨e₁, he₁, hmk21, hv12⟩ := hp.2 e₂ he₂
      exact ⟨e₁, he₁, hmk21.trans ((congrArg (MapKey.rename p.inverse) hmk32).trans (by rw [hinv, MapKey.rename_then])),
        varLayoutPermEquiv_then hv12 hv23⟩
  | .scalar _, .map _, _ | .map _, .scalar _, _ => unfold VarLayoutPermEquiv at hp; exact False.elim hp
  | .scalar _, .scalar _, .map _ | .map _, .map _, .scalar _ => unfold VarLayoutPermEquiv at hq; exact False.elim hq
termination_by sizeOf vl₁
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem he₁
    cases e₁; simp_all; omega

private theorem varLayoutPermEquiv_inverse {p : GroupPerm sizes}
    {vl₁ vl₂ : VarLayout sizes PCount DCount NCount SCount}
    (hp : VarLayoutPermEquiv m.phaseInfo m.dataInfo m.natInfo m.setInfo p vl₁ vl₂) :
    VarLayoutPermEquiv m.phaseInfo m.dataInfo m.natInfo m.setInfo p.inverse vl₂ vl₁ := by
  match vl₁, vl₂ with
  | .scalar sr₁, .scalar sr₂ =>
    unfold VarLayoutPermEquiv at hp ⊢
    rw [← hp, m.permSlotRef_inverse p sr₁]
  | .map es₁, .map es₂ =>
    unfold VarLayoutPermEquiv at hp ⊢
    have hinv : p.inverse.inverse = p := GroupPerm.ext fun _ _ => rfl
    exact ⟨fun e₂ he₂ =>
             let ⟨e₁, he₁, hmk, hv⟩ := hp.2 e₂ he₂
             ⟨e₁, he₁, hmk, varLayoutPermEquiv_inverse hv⟩,
           fun e₁ he₁ =>
             let ⟨e₂, he₂, hmk, hv⟩ := hp.1 e₁ he₁
             ⟨e₂, he₂, by rw [hinv]; exact hmk, varLayoutPermEquiv_inverse hv⟩⟩
  | .scalar _, .map _ | .map _, .scalar _ => unfold VarLayoutPermEquiv at hp; exact False.elim hp
termination_by sizeOf vl₁
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem he₁
    cases e₁; simp_all; omega

/-- Semantic equivariance invariant propagated across `GeneratedMem m.gens`. -/
structure PermEquiv (p : GroupPerm sizes) : Prop where
  actClosed : InfoClosedTwoSided m.actInfo p
  layoutEq : ∀ v, VarLayoutPermEquiv m.phaseInfo m.dataInfo m.natInfo m.setInfo p (m.varLayout v) (m.varLayout v)
  phaseAtomId_eq : ∀ i ph, m.phaseAtomId (permIdx m.phaseInfo p i) ph = m.phaseAtomId i ph
  phaseRank_eq : ∀ i ph, m.spec.phaseRank (permIdx m.phaseInfo p i) ph = m.spec.phaseRank i ph
  obsPhaseClass_eq : ∀ i ph, m.spec.obsPhaseClass (permIdx m.phaseInfo p i) ph = m.spec.obsPhaseClass i ph
  consPhaseClass_eq : ∀ i ph, m.spec.consPhaseClass (permIdx m.phaseInfo p i) ph = m.spec.consPhaseClass i ph
  actConsPhaseClass_eq : ∀ i ph, m.spec.actConsPhaseClass (permIdx m.phaseInfo p i) ph = m.spec.actConsPhaseClass i ph
  actSafePhaseClass_eq : ∀ i ph, m.spec.actSafePhaseClass (permIdx m.phaseInfo p i) ph = m.spec.actSafePhaseClass i ph
  obsData_eq : ∀ j, m.spec.obsData (permIdx m.dataInfo p j) = m.spec.obsData j
  consData_eq : ∀ j, m.spec.consData (permIdx m.dataInfo p j) = m.spec.consData j
  actConsData_eq : ∀ j, m.spec.actConsData (permIdx m.dataInfo p j) = m.spec.actConsData j
  actSafeData_eq : ∀ j, m.spec.actSafeData (permIdx m.dataInfo p j) = m.spec.actSafeData j
  natMeasureKind_eq : ∀ k, m.spec.natMeasureKind (permIdx m.natInfo p k) = m.spec.natMeasureKind k
  obsNat_eq : ∀ k, m.spec.obsNat (permIdx m.natInfo p k) = m.spec.obsNat k
  consNat_eq : ∀ k, m.spec.consNat (permIdx m.natInfo p k) = m.spec.consNat k
  actConsNat_eq : ∀ k, m.spec.actConsNat (permIdx m.natInfo p k) = m.spec.actConsNat k
  actSafeNat_eq : ∀ k, m.spec.actSafeNat (permIdx m.natInfo p k) = m.spec.actSafeNat k
  obsSet_eq : ∀ l, m.spec.obsSet (permIdx m.setInfo p l) = m.spec.obsSet l
  antiMonoObsSet_eq : ∀ l, m.spec.antiMonoObsSet (permIdx m.setInfo p l) = m.spec.antiMonoObsSet l
  obsSetElemId_eq : ∀ l, m.obsSetElemId (permIdx m.setInfo p l) = m.obsSetElemId l
  consSet_eq : ∀ l, m.spec.consSet (permIdx m.setInfo p l) = m.spec.consSet l
  actConsSet_eq : ∀ l, m.spec.actConsSet (permIdx m.setInfo p l) = m.spec.actConsSet l
  actSafeSet_eq : ∀ l, m.spec.actSafeSet (permIdx m.setInfo p l) = m.spec.actSafeSet l
  tauClosed : ∀ a, (permIdx m.actInfo p a).val < TauCount ↔ a.val < TauCount
  actWitnessArity_eq : ∀ a, m.actWitnessArity (permIdx m.actInfo p a) = m.actWitnessArity a
  actFormId_eq : ∀ a, m.actFormId (permIdx m.actInfo p a) = m.actFormId a
  actMonoGuard_eq : ∀ a, permSymMonoGuard (permIdx m.setInfo p) (m.actMonoGuard a) = m.actMonoGuard (permIdx m.actInfo p a)
  readsPhase_eq : ∀ a i, m.spec.readsPhase (permIdx m.actInfo p a) (permIdx m.phaseInfo p i) = m.spec.readsPhase a i
  writesPhase_eq : ∀ a i, m.spec.writesPhase (permIdx m.actInfo p a) (permIdx m.phaseInfo p i) = m.spec.writesPhase a i
  guardPhase_eq : ∀ a i, m.spec.guardPhase (permIdx m.actInfo p a) (permIdx m.phaseInfo p i) = m.spec.guardPhase a i
  guardPhaseAllow_eq : ∀ a i ph, m.spec.guardPhaseAllow (permIdx m.actInfo p a) (permIdx m.phaseInfo p i) ph = m.spec.guardPhaseAllow a i ph
  readsData_eq : ∀ a j, m.spec.readsData (permIdx m.actInfo p a) (permIdx m.dataInfo p j) = m.spec.readsData a j
  writesData_eq : ∀ a j, m.spec.writesData (permIdx m.actInfo p a) (permIdx m.dataInfo p j) = m.spec.writesData a j
  readsNat_eq : ∀ a k, m.spec.readsNat (permIdx m.actInfo p a) (permIdx m.natInfo p k) = m.spec.readsNat a k
  writesNat_eq : ∀ a k, m.spec.writesNat (permIdx m.actInfo p a) (permIdx m.natInfo p k) = m.spec.writesNat a k
  guardNatLo_eq : ∀ a k, m.spec.guardNatLo (permIdx m.actInfo p a) (permIdx m.natInfo p k) = m.spec.guardNatLo a k
  guardNatHi_eq : ∀ a k, m.spec.guardNatHi (permIdx m.actInfo p a) (permIdx m.natInfo p k) = m.spec.guardNatHi a k
  readsSet_eq : ∀ a l, m.spec.readsSet (permIdx m.actInfo p a) (permIdx m.setInfo p l) = m.spec.readsSet a l
  monoReadsSet_eq : ∀ a l, m.spec.monoReadsSet (permIdx m.actInfo p a) (permIdx m.setInfo p l) = m.spec.monoReadsSet a l
  setOp_eq : ∀ a l, m.spec.setOp (permIdx m.actInfo p a) (permIdx m.setInfo p l) = m.spec.setOp a l
  tauGuardId_eq : ∀ (t : Fin TauCount) (h : (permIdx m.actInfo p (m.tauAct t)).val < TauCount),
    m.tauGuardId ⟨(permIdx m.actInfo p (m.tauAct t)).val, h⟩ = m.tauGuardId t
  tauMonoGuard_eq : ∀ (t : Fin TauCount) (h : (permIdx m.actInfo p (m.tauAct t)).val < TauCount),
    permSymMonoGuard (permIdx m.setInfo p) (m.tauMonoGuard t) = m.tauMonoGuard ⟨(permIdx m.actInfo p (m.tauAct t)).val, h⟩
  tauPhaseExpr_eq : ∀ (t : Fin TauCount) (h : (permIdx m.actInfo p (m.tauAct t)).val < TauCount) (i : Fin PCount),
    m.spec.tauPhaseExpr ⟨(permIdx m.actInfo p (m.tauAct t)).val, h⟩ (permIdx m.phaseInfo p i) = m.spec.tauPhaseExpr t i
  tauCondId_eq : ∀ (t : Fin TauCount) (h : (permIdx m.actInfo p (m.tauAct t)).val < TauCount) (i : Fin PCount),
    (m.spec.tauPhaseExpr t i).allCondIds
      (fun cid => decide (m.tauCondId ⟨(permIdx m.actInfo p (m.tauAct t)).val, h⟩ cid = m.tauCondId t cid)) = true
  tauDataId_eq : ∀ (t : Fin TauCount) (h : (permIdx m.actInfo p (m.tauAct t)).val < TauCount) (j : Fin DCount),
    m.spec.writesData (m.tauAct t) j = true →
    m.tauDataId ⟨(permIdx m.actInfo p (m.tauAct t)).val, h⟩ (permIdx m.dataInfo p j) = m.tauDataId t j
  tauNatOp_eq : ∀ (t : Fin TauCount) (h : (permIdx m.actInfo p (m.tauAct t)).val < TauCount) (k : Fin NCount),
    m.spec.tauNatOp ⟨(permIdx m.actInfo p (m.tauAct t)).val, h⟩ (permIdx m.natInfo p k) = m.spec.tauNatOp t k
  tauNatId_eq : ∀ (t : Fin TauCount) (h : (permIdx m.actInfo p (m.tauAct t)).val < TauCount) (k : Fin NCount),
    m.spec.writesNat (m.tauAct t) k = true → m.spec.tauNatOp t k = .other →
    m.tauNatId ⟨(permIdx m.actInfo p (m.tauAct t)).val, h⟩ (permIdx m.natInfo p k) = m.tauNatId t k
  tauSetAddId_eq : ∀ (t : Fin TauCount) (h : (permIdx m.actInfo p (m.tauAct t)).val < TauCount) (l : Fin SCount),
    m.spec.setOp (m.tauAct t) l = .union →
    m.tauSetAddId ⟨(permIdx m.actInfo p (m.tauAct t)).val, h⟩ (permIdx m.setInfo p l) = m.tauSetAddId t l
  tauSetOtherId_eq : ∀ (t : Fin TauCount) (h : (permIdx m.actInfo p (m.tauAct t)).val < TauCount) (l : Fin SCount),
    m.spec.setOp (m.tauAct t) l = .other →
    m.tauSetOtherId ⟨(permIdx m.actInfo p (m.tauAct t)).val, h⟩ (permIdx m.setInfo p l) = m.tauSetOtherId t l

private theorem allCondIds_imp {e : PhaseExpr PhaseCount} {P Q : Nat → Bool}
    (hP : e.allCondIds P = true) (himp : ∀ cid, P cid = true → Q cid = true) :
    e.allCondIds Q = true := by
  induction e with
  | const _ => rfl
  | ite cid _ _ ihy ihn =>
    simp only [PhaseExpr.allCondIds, Bool.and_eq_true] at hP ⊢
    exact ⟨⟨himp cid hP.1.1, ihy hP.1.2⟩, ihn hP.2⟩

private theorem allCondIds_and {e : PhaseExpr PhaseCount} {P Q : Nat → Bool}
    (hP : e.allCondIds P = true) (hQ : e.allCondIds Q = true) :
    e.allCondIds (fun cid => P cid && Q cid) = true := by
  induction e with
  | const _ => rfl
  | ite _ _ _ ihy ihn =>
    simp only [PhaseExpr.allCondIds, Bool.and_eq_true] at hP hQ ⊢
    exact ⟨⟨⟨hP.1.1, hQ.1.1⟩, ihy hP.1.2 hQ.1.2⟩, ihn hP.2 hQ.2⟩

private theorem eq1_then {N : Nat} {α : Type} {info : Fin N → Option (KeyTag sizes)}
    (hu : infoUnique info = true) {p q : GroupPerm sizes}
    (hpC : InfoClosed info p) (hqC : InfoClosed info q) {f : Fin N → α}
    (hp : ∀ i, f (permIdx info p i) = f i) (hq : ∀ i, f (permIdx info q i) = f i) (i : Fin N) :
    f (permIdx info (p.then q) i) = f i := by
  rw [permIdx_then hu hpC hqC, hq, hp]

private theorem eq1_inv {N : Nat} {α : Type} {info : Fin N → Option (KeyTag sizes)}
    (hu : infoUnique info = true) {p : GroupPerm sizes} (hpC : InfoClosedTwoSided info p)
    {f : Fin N → α} (hp : ∀ i, f (permIdx info p i) = f i) (i : Fin N) :
    f (permIdx info p.inverse i) = f i := by
  have h := hp (permIdx info p.inverse i)
  rw [permIdx_inverse_right hu hpC] at h; exact h.symm

private theorem eq2_then {N₁ N₂ : Nat} {α : Type}
    {info₁ : Fin N₁ → Option (KeyTag sizes)} {info₂ : Fin N₂ → Option (KeyTag sizes)}
    (hu₁ : infoUnique info₁ = true) (hu₂ : infoUnique info₂ = true) {p q : GroupPerm sizes}
    (hp₁ : InfoClosed info₁ p) (hq₁ : InfoClosed info₁ q) (hp₂ : InfoClosed info₂ p) (hq₂ : InfoClosed info₂ q)
    {f : Fin N₁ → Fin N₂ → α}
    (hp : ∀ a i, f (permIdx info₁ p a) (permIdx info₂ p i) = f a i)
    (hq : ∀ a i, f (permIdx info₁ q a) (permIdx info₂ q i) = f a i) (a : Fin N₁) (i : Fin N₂) :
    f (permIdx info₁ (p.then q) a) (permIdx info₂ (p.then q) i) = f a i := by
  rw [permIdx_then hu₁ hp₁ hq₁, permIdx_then hu₂ hp₂ hq₂, hq, hp]

private theorem eq2_inv {N₁ N₂ : Nat} {α : Type}
    {info₁ : Fin N₁ → Option (KeyTag sizes)} {info₂ : Fin N₂ → Option (KeyTag sizes)}
    (hu₁ : infoUnique info₁ = true) (hu₂ : infoUnique info₂ = true) {p : GroupPerm sizes}
    (hp₁ : InfoClosedTwoSided info₁ p) (hp₂ : InfoClosedTwoSided info₂ p)
    {f : Fin N₁ → Fin N₂ → α}
    (hp : ∀ a i, f (permIdx info₁ p a) (permIdx info₂ p i) = f a i) (a : Fin N₁) (i : Fin N₂) :
    f (permIdx info₁ p.inverse a) (permIdx info₂ p.inverse i) = f a i := by
  have h := hp (permIdx info₁ p.inverse a) (permIdx info₂ p.inverse i)
  rw [permIdx_inverse_right hu₁ hp₁, permIdx_inverse_right hu₂ hp₂] at h; exact h.symm

private theorem permEquivOk_sound {p : GroupPerm sizes}
    (h : permEquivOk m.spec m.phaseInfo m.dataInfo m.natInfo m.setInfo m.actInfo m.varLayout m.phaseAtomId
      m.actWitnessArity m.actFormId m.actMonoGuard m.tauGuardId m.tauMonoGuard m.tauCondId
      m.tauDataId m.tauNatId m.tauSetAddId m.tauSetOtherId m.obsSetElemId p = true) :
    m.PermEquiv p := by
  unfold permEquivOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hAF, hAB⟩, hLay⟩, ⟨⟨⟨hSlP, hSlD⟩, hSlN⟩, hSlS⟩⟩, hAct⟩, hTau⟩ := h
  refine {
    actClosed := ⟨infoClosedByPerm_sound hAF, infoClosedByPerm_sound hAB⟩
    layoutEq := fun v => varLayoutPermEquiv_sound (finAll_eq_true hLay v)
    phaseAtomId_eq := fun i ph => by
      have hi := finAll_eq_true (finAll_eq_true hSlP i) ph; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1.1.1.1.1
    phaseRank_eq := fun i ph => by
      have hi := finAll_eq_true (finAll_eq_true hSlP i) ph; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1.1.1.1.2
    obsPhaseClass_eq := fun i ph => by
      have hi := finAll_eq_true (finAll_eq_true hSlP i) ph; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1.1.1.2
    consPhaseClass_eq := fun i ph => by
      have hi := finAll_eq_true (finAll_eq_true hSlP i) ph; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1.1.2
    actConsPhaseClass_eq := fun i ph => by
      have hi := finAll_eq_true (finAll_eq_true hSlP i) ph; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1.2
    actSafePhaseClass_eq := fun i ph => by
      have hi := finAll_eq_true (finAll_eq_true hSlP i) ph; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.2
    obsData_eq := fun j => by
      have hj := finAll_eq_true hSlD j; simp only [Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.1.1.1
    consData_eq := fun j => by
      have hj := finAll_eq_true hSlD j; simp only [Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.1.1.2
    actConsData_eq := fun j => by
      have hj := finAll_eq_true hSlD j; simp only [Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.1.2
    actSafeData_eq := fun j => by
      have hj := finAll_eq_true hSlD j; simp only [Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.2
    natMeasureKind_eq := fun k => by
      have hk := finAll_eq_true hSlN k; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1.1.1.1
    obsNat_eq := fun k => by
      have hk := finAll_eq_true hSlN k; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1.1.1.2
    consNat_eq := fun k => by
      have hk := finAll_eq_true hSlN k; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1.1.2
    actConsNat_eq := fun k => by
      have hk := finAll_eq_true hSlN k; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1.2
    actSafeNat_eq := fun k => by
      have hk := finAll_eq_true hSlN k; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.2
    obsSet_eq := fun l => by
      have hl := finAll_eq_true hSlS l; simp only [Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1.1.1.1.1
    antiMonoObsSet_eq := fun l => by
      have hl := finAll_eq_true hSlS l; simp only [Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1.1.1.1.2
    obsSetElemId_eq := fun l => by
      have hl := finAll_eq_true hSlS l; simp only [Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1.1.1.2
    consSet_eq := fun l => by
      have hl := finAll_eq_true hSlS l; simp only [Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1.1.2
    actConsSet_eq := fun l => by
      have hl := finAll_eq_true hSlS l; simp only [Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1.2
    actSafeSet_eq := fun l => by
      have hl := finAll_eq_true hSlS l; simp only [Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.2
    tauClosed := fun a => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ⟨fun hlt => of_decide_eq_true (ha.1.1.1.1.1.1.1.symm.trans (decide_eq_true hlt)),
             fun hlt => of_decide_eq_true (ha.1.1.1.1.1.1.1.trans (decide_eq_true hlt))⟩
    actWitnessArity_eq := fun a => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1.1.1.1.1.1.2
    actFormId_eq := fun a => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1.1.1.1.1.2
    actMonoGuard_eq := fun a => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1.1.1.1.2
    readsPhase_eq := fun a i => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hi := finAll_eq_true ha.1.1.1.2 i; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1.1.1
    writesPhase_eq := fun a i => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hi := finAll_eq_true ha.1.1.1.2 i; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1.1.2
    guardPhase_eq := fun a i => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hi := finAll_eq_true ha.1.1.1.2 i; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1.2
    guardPhaseAllow_eq := fun a i ph => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hi := finAll_eq_true ha.1.1.1.2 i; simp only [Bool.and_eq_true] at hi
      exact decide_eq_true_eq.mp (finAll_eq_true hi.2 ph)
    readsData_eq := fun a j => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hj := finAll_eq_true ha.1.1.2 j; simp only [Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.1
    writesData_eq := fun a j => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hj := finAll_eq_true ha.1.1.2 j; simp only [Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.2
    readsNat_eq := fun a k => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hk := finAll_eq_true ha.1.2 k; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1.1.1
    writesNat_eq := fun a k => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hk := finAll_eq_true ha.1.2 k; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1.1.2
    guardNatLo_eq := fun a k => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hk := finAll_eq_true ha.1.2 k; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1.2
    guardNatHi_eq := fun a k => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hk := finAll_eq_true ha.1.2 k; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.2
    readsSet_eq := fun a l => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hl := finAll_eq_true ha.2 l; simp only [Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1.1
    monoReadsSet_eq := fun a l => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hl := finAll_eq_true ha.2 l; simp only [Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1.2
    setOp_eq := fun a l => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hl := finAll_eq_true ha.2 l; simp only [Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.2
    tauGuardId_eq := fun t hlt => by
      have ht := finAll_eq_true hTau t; simp only [tauAct] at hlt
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at ht; exact ht.1.1.1.1.1
    tauMonoGuard_eq := fun t hlt => by
      have ht := finAll_eq_true hTau t; simp only [tauAct] at hlt
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at ht; exact ht.1.1.1.1.2
    tauPhaseExpr_eq := fun t hlt i => by
      have ht := finAll_eq_true hTau t; simp only [tauAct] at hlt
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at ht
      have hi := finAll_eq_true ht.1.1.1.2 i; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1
    tauCondId_eq := fun t hlt i => by
      have ht := finAll_eq_true hTau t; simp only [tauAct] at hlt
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at ht
      have hi := finAll_eq_true ht.1.1.1.2 i; simp only [Bool.and_eq_true] at hi; exact hi.2
    tauDataId_eq := fun t hlt j hw => by
      have ht := finAll_eq_true hTau t; simp only [tauAct] at hlt hw
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at ht
      have hj := finAll_eq_true ht.1.1.2 j; simp only [hw, ite_true, decide_eq_true_eq] at hj; exact hj
    tauNatOp_eq := fun t hlt k => by
      have ht := finAll_eq_true hTau t; simp only [tauAct] at hlt
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at ht
      have hk := finAll_eq_true ht.1.2 k; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1
    tauNatId_eq := fun t hlt k hw hop => by
      have ht := finAll_eq_true hTau t; simp only [tauAct] at hlt hw
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at ht
      have hk := finAll_eq_true ht.1.2 k
      simp only [Bool.and_eq_true, hw, ite_true, hop, decide_eq_true_eq] at hk; exact hk.2
    tauSetAddId_eq := fun t hlt l hop => by
      have ht := finAll_eq_true hTau t; simp only [tauAct] at hlt hop
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at ht
      have hl := finAll_eq_true ht.2 l; simp only [hop, decide_eq_true_eq] at hl; exact hl
    tauSetOtherId_eq := fun t hlt l hop => by
      have ht := finAll_eq_true hTau t; simp only [tauAct] at hlt hop
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at ht
      have hl := finAll_eq_true ht.2 l; simp only [hop, decide_eq_true_eq] at hl; exact hl
  }

private theorem tau_id_fin (t : Fin TauCount)
    (hlt : (permIdx m.actInfo GroupPerm.identity (m.tauAct t)).val < TauCount) :
    (⟨(permIdx m.actInfo GroupPerm.identity (m.tauAct t)).val, hlt⟩ : Fin TauCount) = t := by
  apply Fin.ext; simp [permIdx_identity m.actInfo_unique, tauAct]

private theorem allCondIds_true (e : PhaseExpr PhaseCount) :
    e.allCondIds (fun _ => true) = true := by
  induction e with
  | const _ => rfl
  | ite _ _ _ ihy ihn => simp [PhaseExpr.allCondIds, ihy, ihn]

private theorem permSymMonoGuard_set_id (g : SymMonoGuard SCount) :
    permSymMonoGuard (permIdx m.setInfo GroupPerm.identity) g = g := by
  have hfn : permIdx m.setInfo GroupPerm.identity = id := funext (permIdx_identity m.setInfo_unique)
  rw [hfn, permSymMonoGuard_id]

private theorem permEquiv_identity : m.PermEquiv GroupPerm.identity where
  actClosed := infoClosedTwoSided_identity m.actInfo
  layoutEq := fun v => m.varLayoutPermEquiv_identity (m.varLayout v)
  phaseAtomId_eq := fun _ _ => by rw [permIdx_identity m.phaseInfo_unique]
  phaseRank_eq := fun _ _ => by rw [permIdx_identity m.phaseInfo_unique]
  obsPhaseClass_eq := fun _ _ => by rw [permIdx_identity m.phaseInfo_unique]
  consPhaseClass_eq := fun _ _ => by rw [permIdx_identity m.phaseInfo_unique]
  actConsPhaseClass_eq := fun _ _ => by rw [permIdx_identity m.phaseInfo_unique]
  actSafePhaseClass_eq := fun _ _ => by rw [permIdx_identity m.phaseInfo_unique]
  obsData_eq := fun _ => by rw [permIdx_identity m.dataInfo_unique]
  consData_eq := fun _ => by rw [permIdx_identity m.dataInfo_unique]
  actConsData_eq := fun _ => by rw [permIdx_identity m.dataInfo_unique]
  actSafeData_eq := fun _ => by rw [permIdx_identity m.dataInfo_unique]
  natMeasureKind_eq := fun _ => by rw [permIdx_identity m.natInfo_unique]
  obsNat_eq := fun _ => by rw [permIdx_identity m.natInfo_unique]
  consNat_eq := fun _ => by rw [permIdx_identity m.natInfo_unique]
  actConsNat_eq := fun _ => by rw [permIdx_identity m.natInfo_unique]
  actSafeNat_eq := fun _ => by rw [permIdx_identity m.natInfo_unique]
  obsSet_eq := fun _ => by rw [permIdx_identity m.setInfo_unique]
  antiMonoObsSet_eq := fun _ => by rw [permIdx_identity m.setInfo_unique]
  obsSetElemId_eq := fun _ => by rw [permIdx_identity m.setInfo_unique]
  consSet_eq := fun _ => by rw [permIdx_identity m.setInfo_unique]
  actConsSet_eq := fun _ => by rw [permIdx_identity m.setInfo_unique]
  actSafeSet_eq := fun _ => by rw [permIdx_identity m.setInfo_unique]
  tauClosed := fun _ => by rw [permIdx_identity m.actInfo_unique]
  actWitnessArity_eq := fun _ => by rw [permIdx_identity m.actInfo_unique]
  actFormId_eq := fun _ => by rw [permIdx_identity m.actInfo_unique]
  actMonoGuard_eq := fun a => by rw [permIdx_identity m.actInfo_unique, m.permSymMonoGuard_set_id]
  readsPhase_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.phaseInfo_unique]
  writesPhase_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.phaseInfo_unique]
  guardPhase_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.phaseInfo_unique]
  guardPhaseAllow_eq := fun _ _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.phaseInfo_unique]
  readsData_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.dataInfo_unique]
  writesData_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.dataInfo_unique]
  readsNat_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.natInfo_unique]
  writesNat_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.natInfo_unique]
  guardNatLo_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.natInfo_unique]
  guardNatHi_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.natInfo_unique]
  readsSet_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.setInfo_unique]
  monoReadsSet_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.setInfo_unique]
  setOp_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.setInfo_unique]
  tauGuardId_eq := fun t hlt => by rw [m.tau_id_fin t hlt]
  tauMonoGuard_eq := fun t hlt => by rw [m.tau_id_fin t hlt, m.permSymMonoGuard_set_id]
  tauPhaseExpr_eq := fun t hlt _ => by rw [m.tau_id_fin t hlt, permIdx_identity m.phaseInfo_unique]
  tauCondId_eq := fun t hlt i => by rw [m.tau_id_fin t hlt]; simp only [decide_true]; exact allCondIds_true _
  tauDataId_eq := fun t hlt _ _ => by rw [m.tau_id_fin t hlt, permIdx_identity m.dataInfo_unique]
  tauNatOp_eq := fun t hlt _ => by rw [m.tau_id_fin t hlt, permIdx_identity m.natInfo_unique]
  tauNatId_eq := fun t hlt _ _ _ => by rw [m.tau_id_fin t hlt, permIdx_identity m.natInfo_unique]
  tauSetAddId_eq := fun t hlt _ _ => by rw [m.tau_id_fin t hlt, permIdx_identity m.setInfo_unique]
  tauSetOtherId_eq := fun t hlt _ _ => by rw [m.tau_id_fin t hlt, permIdx_identity m.setInfo_unique]

private theorem tau_then_fin {p q : GroupPerm sizes} (hp : m.PermEquiv p) (hq : m.PermEquiv q)
    (t : Fin TauCount) (hlt : (permIdx m.actInfo (p.then q) (m.tauAct t)).val < TauCount) :
    let hp_lt : (permIdx m.actInfo p (m.tauAct t)).val < TauCount := (hp.tauClosed _).mpr t.isLt
    let tp : Fin TauCount := ⟨(permIdx m.actInfo p (m.tauAct t)).val, hp_lt⟩
    let hq_lt : (permIdx m.actInfo q (m.tauAct tp)).val < TauCount := (hq.tauClosed _).mpr hp_lt
    (⟨(permIdx m.actInfo (p.then q) (m.tauAct t)).val, hlt⟩ : Fin TauCount) =
      ⟨(permIdx m.actInfo q (m.tauAct tp)).val, hq_lt⟩ := by
  apply Fin.ext; simp [tauAct, permIdx_then m.actInfo_unique hp.actClosed.1 hq.actClosed.1]

private theorem permEquiv_then {p q : GroupPerm sizes}
    (hp : m.PermEquiv p) (hq : m.PermEquiv q) : m.PermEquiv (p.then q) where
  actClosed := infoClosedTwoSided_then hp.actClosed hq.actClosed
  layoutEq := fun v => m.varLayoutPermEquiv_then (hp.layoutEq v) (hq.layoutEq v)
  phaseAtomId_eq := fun i ph => eq1_then m.phaseInfo_unique (m.phase_cl p).1 (m.phase_cl q).1
    (f := fun x => m.phaseAtomId x ph) (fun x => hp.phaseAtomId_eq x ph) (fun x => hq.phaseAtomId_eq x ph) i
  phaseRank_eq := fun i ph => eq1_then m.phaseInfo_unique (m.phase_cl p).1 (m.phase_cl q).1
    (f := fun x => m.spec.phaseRank x ph) (fun x => hp.phaseRank_eq x ph) (fun x => hq.phaseRank_eq x ph) i
  obsPhaseClass_eq := fun i ph => eq1_then m.phaseInfo_unique (m.phase_cl p).1 (m.phase_cl q).1
    (f := fun x => m.spec.obsPhaseClass x ph) (fun x => hp.obsPhaseClass_eq x ph) (fun x => hq.obsPhaseClass_eq x ph) i
  consPhaseClass_eq := fun i ph => eq1_then m.phaseInfo_unique (m.phase_cl p).1 (m.phase_cl q).1
    (f := fun x => m.spec.consPhaseClass x ph) (fun x => hp.consPhaseClass_eq x ph) (fun x => hq.consPhaseClass_eq x ph) i
  actConsPhaseClass_eq := fun i ph => eq1_then m.phaseInfo_unique (m.phase_cl p).1 (m.phase_cl q).1
    (f := fun x => m.spec.actConsPhaseClass x ph) (fun x => hp.actConsPhaseClass_eq x ph) (fun x => hq.actConsPhaseClass_eq x ph) i
  actSafePhaseClass_eq := fun i ph => eq1_then m.phaseInfo_unique (m.phase_cl p).1 (m.phase_cl q).1
    (f := fun x => m.spec.actSafePhaseClass x ph) (fun x => hp.actSafePhaseClass_eq x ph) (fun x => hq.actSafePhaseClass_eq x ph) i
  obsData_eq := eq1_then m.dataInfo_unique (m.data_cl p).1 (m.data_cl q).1 hp.obsData_eq hq.obsData_eq
  consData_eq := eq1_then m.dataInfo_unique (m.data_cl p).1 (m.data_cl q).1 hp.consData_eq hq.consData_eq
  actConsData_eq := eq1_then m.dataInfo_unique (m.data_cl p).1 (m.data_cl q).1 hp.actConsData_eq hq.actConsData_eq
  actSafeData_eq := eq1_then m.dataInfo_unique (m.data_cl p).1 (m.data_cl q).1 hp.actSafeData_eq hq.actSafeData_eq
  natMeasureKind_eq := eq1_then m.natInfo_unique (m.nat_cl p).1 (m.nat_cl q).1 hp.natMeasureKind_eq hq.natMeasureKind_eq
  obsNat_eq := eq1_then m.natInfo_unique (m.nat_cl p).1 (m.nat_cl q).1 hp.obsNat_eq hq.obsNat_eq
  consNat_eq := eq1_then m.natInfo_unique (m.nat_cl p).1 (m.nat_cl q).1 hp.consNat_eq hq.consNat_eq
  actConsNat_eq := eq1_then m.natInfo_unique (m.nat_cl p).1 (m.nat_cl q).1 hp.actConsNat_eq hq.actConsNat_eq
  actSafeNat_eq := eq1_then m.natInfo_unique (m.nat_cl p).1 (m.nat_cl q).1 hp.actSafeNat_eq hq.actSafeNat_eq
  obsSet_eq := eq1_then m.setInfo_unique (m.set_cl p).1 (m.set_cl q).1 hp.obsSet_eq hq.obsSet_eq
  antiMonoObsSet_eq := eq1_then m.setInfo_unique (m.set_cl p).1 (m.set_cl q).1 hp.antiMonoObsSet_eq hq.antiMonoObsSet_eq
  obsSetElemId_eq := eq1_then m.setInfo_unique (m.set_cl p).1 (m.set_cl q).1 hp.obsSetElemId_eq hq.obsSetElemId_eq
  consSet_eq := eq1_then m.setInfo_unique (m.set_cl p).1 (m.set_cl q).1 hp.consSet_eq hq.consSet_eq
  actConsSet_eq := eq1_then m.setInfo_unique (m.set_cl p).1 (m.set_cl q).1 hp.actConsSet_eq hq.actConsSet_eq
  actSafeSet_eq := eq1_then m.setInfo_unique (m.set_cl p).1 (m.set_cl q).1 hp.actSafeSet_eq hq.actSafeSet_eq
  tauClosed := fun a => by
    rw [permIdx_then m.actInfo_unique hp.actClosed.1 hq.actClosed.1]; exact (hq.tauClosed _).trans (hp.tauClosed a)
  actWitnessArity_eq := eq1_then m.actInfo_unique hp.actClosed.1 hq.actClosed.1 hp.actWitnessArity_eq hq.actWitnessArity_eq
  actFormId_eq := eq1_then m.actInfo_unique hp.actClosed.1 hq.actClosed.1 hp.actFormId_eq hq.actFormId_eq
  actMonoGuard_eq := fun a => by
    have hfn : permIdx m.setInfo (p.then q) = fun x => permIdx m.setInfo q (permIdx m.setInfo p x) :=
      funext (permIdx_then m.setInfo_unique (m.set_cl p).1 (m.set_cl q).1)
    rw [hfn, permSymMonoGuard_comp, hp.actMonoGuard_eq, hq.actMonoGuard_eq,
        ← permIdx_then m.actInfo_unique hp.actClosed.1 hq.actClosed.1]
  readsPhase_eq := eq2_then m.actInfo_unique m.phaseInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.phase_cl p).1 (m.phase_cl q).1 hp.readsPhase_eq hq.readsPhase_eq
  writesPhase_eq := eq2_then m.actInfo_unique m.phaseInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.phase_cl p).1 (m.phase_cl q).1 hp.writesPhase_eq hq.writesPhase_eq
  guardPhase_eq := eq2_then m.actInfo_unique m.phaseInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.phase_cl p).1 (m.phase_cl q).1 hp.guardPhase_eq hq.guardPhase_eq
  guardPhaseAllow_eq := fun a i ph => eq2_then m.actInfo_unique m.phaseInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.phase_cl p).1 (m.phase_cl q).1 (f := fun x y => m.spec.guardPhaseAllow x y ph)
    (fun x y => hp.guardPhaseAllow_eq x y ph) (fun x y => hq.guardPhaseAllow_eq x y ph) a i
  readsData_eq := eq2_then m.actInfo_unique m.dataInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.data_cl p).1 (m.data_cl q).1 hp.readsData_eq hq.readsData_eq
  writesData_eq := eq2_then m.actInfo_unique m.dataInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.data_cl p).1 (m.data_cl q).1 hp.writesData_eq hq.writesData_eq
  readsNat_eq := eq2_then m.actInfo_unique m.natInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.nat_cl p).1 (m.nat_cl q).1 hp.readsNat_eq hq.readsNat_eq
  writesNat_eq := eq2_then m.actInfo_unique m.natInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.nat_cl p).1 (m.nat_cl q).1 hp.writesNat_eq hq.writesNat_eq
  guardNatLo_eq := eq2_then m.actInfo_unique m.natInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.nat_cl p).1 (m.nat_cl q).1 hp.guardNatLo_eq hq.guardNatLo_eq
  guardNatHi_eq := eq2_then m.actInfo_unique m.natInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.nat_cl p).1 (m.nat_cl q).1 hp.guardNatHi_eq hq.guardNatHi_eq
  readsSet_eq := eq2_then m.actInfo_unique m.setInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.set_cl p).1 (m.set_cl q).1 hp.readsSet_eq hq.readsSet_eq
  monoReadsSet_eq := eq2_then m.actInfo_unique m.setInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.set_cl p).1 (m.set_cl q).1 hp.monoReadsSet_eq hq.monoReadsSet_eq
  setOp_eq := eq2_then m.actInfo_unique m.setInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.set_cl p).1 (m.set_cl q).1 hp.setOp_eq hq.setOp_eq
  tauGuardId_eq := fun t hlt => by
    rw [m.tau_then_fin hp hq t hlt, hq.tauGuardId_eq, hp.tauGuardId_eq]
  tauMonoGuard_eq := fun t hlt => by
    rw [m.tau_then_fin hp hq t hlt]
    have hfn : permIdx m.setInfo (p.then q) = fun x => permIdx m.setInfo q (permIdx m.setInfo p x) :=
      funext (permIdx_then m.setInfo_unique (m.set_cl p).1 (m.set_cl q).1)
    rw [hfn, permSymMonoGuard_comp, hp.tauMonoGuard_eq, hq.tauMonoGuard_eq]
  tauPhaseExpr_eq := fun t hlt i => by
    rw [m.tau_then_fin hp hq t hlt, permIdx_then m.phaseInfo_unique (m.phase_cl p).1 (m.phase_cl q).1,
        hq.tauPhaseExpr_eq, hp.tauPhaseExpr_eq]
  tauCondId_eq := fun t hlt i => by
    rw [m.tau_then_fin hp hq t hlt]
    have hp_lt : (permIdx m.actInfo p (m.tauAct t)).val < TauCount := (hp.tauClosed _).mpr t.isLt
    let tp : Fin TauCount := ⟨(permIdx m.actInfo p (m.tauAct t)).val, hp_lt⟩
    have h1 := hp.tauCondId_eq t hp_lt i
    have h2 := hq.tauCondId_eq tp ((hq.tauClosed _).mpr hp_lt) (permIdx m.phaseInfo p i)
    rw [hp.tauPhaseExpr_eq t hp_lt i] at h2
    refine allCondIds_imp (allCondIds_and h1 h2) fun cid hc => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ⊢; exact hc.2.trans hc.1
  tauDataId_eq := fun t hlt j hw => by
    rw [m.tau_then_fin hp hq t hlt, permIdx_then m.dataInfo_unique (m.data_cl p).1 (m.data_cl q).1]
    have hp_lt : (permIdx m.actInfo p (m.tauAct t)).val < TauCount := (hp.tauClosed _).mpr t.isLt
    have hwp : m.spec.writesData (m.tauAct ⟨(permIdx m.actInfo p (m.tauAct t)).val, hp_lt⟩) (permIdx m.dataInfo p j) = true := by
      have : m.tauAct ⟨(permIdx m.actInfo p (m.tauAct t)).val, hp_lt⟩ = permIdx m.actInfo p (m.tauAct t) := Fin.ext rfl
      rw [this, hp.writesData_eq]; exact hw
    rw [hq.tauDataId_eq _ _ _ hwp, hp.tauDataId_eq t hp_lt j hw]
  tauNatOp_eq := fun t hlt k => by
    rw [m.tau_then_fin hp hq t hlt, permIdx_then m.natInfo_unique (m.nat_cl p).1 (m.nat_cl q).1,
        hq.tauNatOp_eq, hp.tauNatOp_eq]
  tauNatId_eq := fun t hlt k hw hop => by
    rw [m.tau_then_fin hp hq t hlt, permIdx_then m.natInfo_unique (m.nat_cl p).1 (m.nat_cl q).1]
    have hp_lt : (permIdx m.actInfo p (m.tauAct t)).val < TauCount := (hp.tauClosed _).mpr t.isLt
    let tp : Fin TauCount := ⟨(permIdx m.actInfo p (m.tauAct t)).val, hp_lt⟩
    have hwp : m.spec.writesNat (m.tauAct tp) (permIdx m.natInfo p k) = true := by
      have : m.tauAct tp = permIdx m.actInfo p (m.tauAct t) := Fin.ext rfl
      rw [this, hp.writesNat_eq]; exact hw
    have hopp : m.spec.tauNatOp tp (permIdx m.natInfo p k) = .other := (hp.tauNatOp_eq t hp_lt k).trans hop
    rw [hq.tauNatId_eq tp _ _ hwp hopp, hp.tauNatId_eq t hp_lt k hw hop]
  tauSetAddId_eq := fun t hlt l hop => by
    rw [m.tau_then_fin hp hq t hlt, permIdx_then m.setInfo_unique (m.set_cl p).1 (m.set_cl q).1]
    have hp_lt : (permIdx m.actInfo p (m.tauAct t)).val < TauCount := (hp.tauClosed _).mpr t.isLt
    let tp : Fin TauCount := ⟨(permIdx m.actInfo p (m.tauAct t)).val, hp_lt⟩
    have hopp : m.spec.setOp (m.tauAct tp) (permIdx m.setInfo p l) = .union := by
      have : m.tauAct tp = permIdx m.actInfo p (m.tauAct t) := Fin.ext rfl
      rw [this, hp.setOp_eq]; exact hop
    rw [hq.tauSetAddId_eq tp _ _ hopp, hp.tauSetAddId_eq t hp_lt l hop]
  tauSetOtherId_eq := fun t hlt l hop => by
    rw [m.tau_then_fin hp hq t hlt, permIdx_then m.setInfo_unique (m.set_cl p).1 (m.set_cl q).1]
    have hp_lt : (permIdx m.actInfo p (m.tauAct t)).val < TauCount := (hp.tauClosed _).mpr t.isLt
    let tp : Fin TauCount := ⟨(permIdx m.actInfo p (m.tauAct t)).val, hp_lt⟩
    have hopp : m.spec.setOp (m.tauAct tp) (permIdx m.setInfo p l) = .other := by
      have : m.tauAct tp = permIdx m.actInfo p (m.tauAct t) := Fin.ext rfl
      rw [this, hp.setOp_eq]; exact hop
    rw [hq.tauSetOtherId_eq tp _ _ hopp, hp.tauSetOtherId_eq t hp_lt l hop]

private theorem tau_inv_back {p : GroupPerm sizes} (hp : m.PermEquiv p)
    (t : Fin TauCount) (hlt : (permIdx m.actInfo p.inverse (m.tauAct t)).val < TauCount) :
    permIdx m.actInfo p (m.tauAct ⟨(permIdx m.actInfo p.inverse (m.tauAct t)).val, hlt⟩) = m.tauAct t := by
  have hta : m.tauAct ⟨(permIdx m.actInfo p.inverse (m.tauAct t)).val, hlt⟩ =
      permIdx m.actInfo p.inverse (m.tauAct t) := Fin.ext rfl
  rw [hta, permIdx_inverse_right m.actInfo_unique hp.actClosed]

private theorem tau_inv_fin {p : GroupPerm sizes} (hp : m.PermEquiv p)
    (t : Fin TauCount) (hlt : (permIdx m.actInfo p.inverse (m.tauAct t)).val < TauCount)
    (hlt2 : (permIdx m.actInfo p (m.tauAct ⟨(permIdx m.actInfo p.inverse (m.tauAct t)).val, hlt⟩)).val < TauCount) :
    (⟨(permIdx m.actInfo p (m.tauAct ⟨(permIdx m.actInfo p.inverse (m.tauAct t)).val, hlt⟩)).val, hlt2⟩ : Fin TauCount) = t :=
  Fin.ext (congrArg (fun x : Fin ActCount => x.val) (m.tau_inv_back hp t hlt))

private theorem permEquiv_inverse {p : GroupPerm sizes} (hp : m.PermEquiv p) :
    m.PermEquiv p.inverse where
  actClosed := infoClosedTwoSided_inverse hp.actClosed
  layoutEq := fun v => m.varLayoutPermEquiv_inverse (hp.layoutEq v)
  phaseAtomId_eq := fun i ph => eq1_inv m.phaseInfo_unique (m.phase_cl p)
    (f := fun x => m.phaseAtomId x ph) (fun x => hp.phaseAtomId_eq x ph) i
  phaseRank_eq := fun i ph => eq1_inv m.phaseInfo_unique (m.phase_cl p)
    (f := fun x => m.spec.phaseRank x ph) (fun x => hp.phaseRank_eq x ph) i
  obsPhaseClass_eq := fun i ph => eq1_inv m.phaseInfo_unique (m.phase_cl p)
    (f := fun x => m.spec.obsPhaseClass x ph) (fun x => hp.obsPhaseClass_eq x ph) i
  consPhaseClass_eq := fun i ph => eq1_inv m.phaseInfo_unique (m.phase_cl p)
    (f := fun x => m.spec.consPhaseClass x ph) (fun x => hp.consPhaseClass_eq x ph) i
  actConsPhaseClass_eq := fun i ph => eq1_inv m.phaseInfo_unique (m.phase_cl p)
    (f := fun x => m.spec.actConsPhaseClass x ph) (fun x => hp.actConsPhaseClass_eq x ph) i
  actSafePhaseClass_eq := fun i ph => eq1_inv m.phaseInfo_unique (m.phase_cl p)
    (f := fun x => m.spec.actSafePhaseClass x ph) (fun x => hp.actSafePhaseClass_eq x ph) i
  obsData_eq := eq1_inv m.dataInfo_unique (m.data_cl p) hp.obsData_eq
  consData_eq := eq1_inv m.dataInfo_unique (m.data_cl p) hp.consData_eq
  actConsData_eq := eq1_inv m.dataInfo_unique (m.data_cl p) hp.actConsData_eq
  actSafeData_eq := eq1_inv m.dataInfo_unique (m.data_cl p) hp.actSafeData_eq
  natMeasureKind_eq := eq1_inv m.natInfo_unique (m.nat_cl p) hp.natMeasureKind_eq
  obsNat_eq := eq1_inv m.natInfo_unique (m.nat_cl p) hp.obsNat_eq
  consNat_eq := eq1_inv m.natInfo_unique (m.nat_cl p) hp.consNat_eq
  actConsNat_eq := eq1_inv m.natInfo_unique (m.nat_cl p) hp.actConsNat_eq
  actSafeNat_eq := eq1_inv m.natInfo_unique (m.nat_cl p) hp.actSafeNat_eq
  obsSet_eq := eq1_inv m.setInfo_unique (m.set_cl p) hp.obsSet_eq
  antiMonoObsSet_eq := eq1_inv m.setInfo_unique (m.set_cl p) hp.antiMonoObsSet_eq
  obsSetElemId_eq := eq1_inv m.setInfo_unique (m.set_cl p) hp.obsSetElemId_eq
  consSet_eq := eq1_inv m.setInfo_unique (m.set_cl p) hp.consSet_eq
  actConsSet_eq := eq1_inv m.setInfo_unique (m.set_cl p) hp.actConsSet_eq
  actSafeSet_eq := eq1_inv m.setInfo_unique (m.set_cl p) hp.actSafeSet_eq
  tauClosed := fun a => by
    have h := hp.tauClosed (permIdx m.actInfo p.inverse a)
    rw [permIdx_inverse_right m.actInfo_unique hp.actClosed] at h; exact h.symm
  actWitnessArity_eq := eq1_inv m.actInfo_unique hp.actClosed hp.actWitnessArity_eq
  actFormId_eq := eq1_inv m.actInfo_unique hp.actClosed hp.actFormId_eq
  actMonoGuard_eq := fun a => by
    have h := congrArg (permSymMonoGuard (permIdx m.setInfo p.inverse)) (hp.actMonoGuard_eq (permIdx m.actInfo p.inverse a))
    rw [permIdx_inverse_right m.actInfo_unique hp.actClosed, ← permSymMonoGuard_comp] at h
    have hfn : (fun x => permIdx m.setInfo p.inverse (permIdx m.setInfo p x)) = id :=
      funext (permIdx_inverse m.setInfo_unique (m.set_cl p))
    rw [hfn, permSymMonoGuard_id] at h
    exact h.symm
  readsPhase_eq := eq2_inv m.actInfo_unique m.phaseInfo_unique hp.actClosed (m.phase_cl p) hp.readsPhase_eq
  writesPhase_eq := eq2_inv m.actInfo_unique m.phaseInfo_unique hp.actClosed (m.phase_cl p) hp.writesPhase_eq
  guardPhase_eq := eq2_inv m.actInfo_unique m.phaseInfo_unique hp.actClosed (m.phase_cl p) hp.guardPhase_eq
  guardPhaseAllow_eq := fun a i ph => eq2_inv m.actInfo_unique m.phaseInfo_unique hp.actClosed (m.phase_cl p)
    (f := fun x y => m.spec.guardPhaseAllow x y ph) (fun x y => hp.guardPhaseAllow_eq x y ph) a i
  readsData_eq := eq2_inv m.actInfo_unique m.dataInfo_unique hp.actClosed (m.data_cl p) hp.readsData_eq
  writesData_eq := eq2_inv m.actInfo_unique m.dataInfo_unique hp.actClosed (m.data_cl p) hp.writesData_eq
  readsNat_eq := eq2_inv m.actInfo_unique m.natInfo_unique hp.actClosed (m.nat_cl p) hp.readsNat_eq
  writesNat_eq := eq2_inv m.actInfo_unique m.natInfo_unique hp.actClosed (m.nat_cl p) hp.writesNat_eq
  guardNatLo_eq := eq2_inv m.actInfo_unique m.natInfo_unique hp.actClosed (m.nat_cl p) hp.guardNatLo_eq
  guardNatHi_eq := eq2_inv m.actInfo_unique m.natInfo_unique hp.actClosed (m.nat_cl p) hp.guardNatHi_eq
  readsSet_eq := eq2_inv m.actInfo_unique m.setInfo_unique hp.actClosed (m.set_cl p) hp.readsSet_eq
  monoReadsSet_eq := eq2_inv m.actInfo_unique m.setInfo_unique hp.actClosed (m.set_cl p) hp.monoReadsSet_eq
  setOp_eq := eq2_inv m.actInfo_unique m.setInfo_unique hp.actClosed (m.set_cl p) hp.setOp_eq
  tauGuardId_eq := fun t hlt => by
    have hb := m.tau_inv_back hp t hlt
    have hlt2 : (permIdx m.actInfo p (m.tauAct ⟨_, hlt⟩)).val < TauCount := by rw [hb]; exact t.isLt
    have h := hp.tauGuardId_eq ⟨_, hlt⟩ hlt2
    rw [m.tau_inv_fin hp t hlt hlt2] at h; exact h.symm
  tauMonoGuard_eq := fun t hlt => by
    have hb := m.tau_inv_back hp t hlt
    have hlt2 : (permIdx m.actInfo p (m.tauAct ⟨_, hlt⟩)).val < TauCount := by rw [hb]; exact t.isLt
    have h := congrArg (permSymMonoGuard (permIdx m.setInfo p.inverse)) (hp.tauMonoGuard_eq ⟨_, hlt⟩ hlt2)
    rw [m.tau_inv_fin hp t hlt hlt2, ← permSymMonoGuard_comp] at h
    have hfn : (fun x => permIdx m.setInfo p.inverse (permIdx m.setInfo p x)) = id :=
      funext (permIdx_inverse m.setInfo_unique (m.set_cl p))
    rw [hfn, permSymMonoGuard_id] at h
    exact h.symm
  tauPhaseExpr_eq := fun t hlt i => by
    have hb := m.tau_inv_back hp t hlt
    have hlt2 : (permIdx m.actInfo p (m.tauAct ⟨_, hlt⟩)).val < TauCount := by rw [hb]; exact t.isLt
    have h := hp.tauPhaseExpr_eq ⟨_, hlt⟩ hlt2 (permIdx m.phaseInfo p.inverse i)
    rw [m.tau_inv_fin hp t hlt hlt2, permIdx_inverse_right m.phaseInfo_unique (m.phase_cl p)] at h; exact h.symm
  tauCondId_eq := fun t hlt i => by
    have hb := m.tau_inv_back hp t hlt
    have hlt2 : (permIdx m.actInfo p (m.tauAct ⟨_, hlt⟩)).val < TauCount := by rw [hb]; exact t.isLt
    have hfin := m.tau_inv_fin hp t hlt hlt2
    have hpe : m.spec.tauPhaseExpr ⟨_, hlt⟩ (permIdx m.phaseInfo p.inverse i) = m.spec.tauPhaseExpr t i := by
      have h := hp.tauPhaseExpr_eq ⟨_, hlt⟩ hlt2 (permIdx m.phaseInfo p.inverse i)
      rw [hfin, permIdx_inverse_right m.phaseInfo_unique (m.phase_cl p)] at h; exact h.symm
    have hc := hp.tauCondId_eq ⟨_, hlt⟩ hlt2 (permIdx m.phaseInfo p.inverse i)
    rw [hfin, hpe] at hc
    exact allCondIds_imp hc fun _ hcid => decide_eq_true (decide_eq_true_eq.mp hcid).symm
  tauDataId_eq := fun t hlt j hw => by
    have hb := m.tau_inv_back hp t hlt
    have hlt2 : (permIdx m.actInfo p (m.tauAct ⟨_, hlt⟩)).val < TauCount := by rw [hb]; exact t.isLt
    have hwi : m.spec.writesData (m.tauAct ⟨_, hlt⟩) (permIdx m.dataInfo p.inverse j) = true := by
      have h := hp.writesData_eq (m.tauAct ⟨_, hlt⟩) (permIdx m.dataInfo p.inverse j)
      rw [hb, permIdx_inverse_right m.dataInfo_unique (m.data_cl p)] at h; exact h.symm.trans hw
    have h := hp.tauDataId_eq ⟨_, hlt⟩ hlt2 (permIdx m.dataInfo p.inverse j) hwi
    rw [m.tau_inv_fin hp t hlt hlt2, permIdx_inverse_right m.dataInfo_unique (m.data_cl p)] at h; exact h.symm
  tauNatOp_eq := fun t hlt k => by
    have hb := m.tau_inv_back hp t hlt
    have hlt2 : (permIdx m.actInfo p (m.tauAct ⟨_, hlt⟩)).val < TauCount := by rw [hb]; exact t.isLt
    have h := hp.tauNatOp_eq ⟨_, hlt⟩ hlt2 (permIdx m.natInfo p.inverse k)
    rw [m.tau_inv_fin hp t hlt hlt2, permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h; exact h.symm
  tauNatId_eq := fun t hlt k hw hop => by
    have hb := m.tau_inv_back hp t hlt
    have hlt2 : (permIdx m.actInfo p (m.tauAct ⟨_, hlt⟩)).val < TauCount := by rw [hb]; exact t.isLt
    have hfin := m.tau_inv_fin hp t hlt hlt2
    have hwi : m.spec.writesNat (m.tauAct ⟨_, hlt⟩) (permIdx m.natInfo p.inverse k) = true := by
      have h := hp.writesNat_eq (m.tauAct ⟨_, hlt⟩) (permIdx m.natInfo p.inverse k)
      rw [hb, permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h; exact h.symm.trans hw
    have hopi : m.spec.tauNatOp ⟨_, hlt⟩ (permIdx m.natInfo p.inverse k) = .other := by
      have h := hp.tauNatOp_eq ⟨_, hlt⟩ hlt2 (permIdx m.natInfo p.inverse k)
      rw [hfin, permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h; exact h.symm.trans hop
    have h := hp.tauNatId_eq ⟨_, hlt⟩ hlt2 (permIdx m.natInfo p.inverse k) hwi hopi
    rw [hfin, permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h; exact h.symm
  tauSetAddId_eq := fun t hlt l hop => by
    have hb := m.tau_inv_back hp t hlt
    have hlt2 : (permIdx m.actInfo p (m.tauAct ⟨_, hlt⟩)).val < TauCount := by rw [hb]; exact t.isLt
    have hfin := m.tau_inv_fin hp t hlt hlt2
    have hopi : m.spec.setOp (m.tauAct ⟨_, hlt⟩) (permIdx m.setInfo p.inverse l) = .union := by
      have h := hp.setOp_eq (m.tauAct ⟨_, hlt⟩) (permIdx m.setInfo p.inverse l)
      rw [hb, permIdx_inverse_right m.setInfo_unique (m.set_cl p)] at h; exact h.symm.trans hop
    have h := hp.tauSetAddId_eq ⟨_, hlt⟩ hlt2 (permIdx m.setInfo p.inverse l) hopi
    rw [hfin, permIdx_inverse_right m.setInfo_unique (m.set_cl p)] at h; exact h.symm
  tauSetOtherId_eq := fun t hlt l hop => by
    have hb := m.tau_inv_back hp t hlt
    have hlt2 : (permIdx m.actInfo p (m.tauAct ⟨_, hlt⟩)).val < TauCount := by rw [hb]; exact t.isLt
    have hfin := m.tau_inv_fin hp t hlt hlt2
    have hopi : m.spec.setOp (m.tauAct ⟨_, hlt⟩) (permIdx m.setInfo p.inverse l) = .other := by
      have h := hp.setOp_eq (m.tauAct ⟨_, hlt⟩) (permIdx m.setInfo p.inverse l)
      rw [hb, permIdx_inverse_right m.setInfo_unique (m.set_cl p)] at h; exact h.symm.trans hop
    have h := hp.tauSetOtherId_eq ⟨_, hlt⟩ hlt2 (permIdx m.setInfo p.inverse l) hopi
    rw [hfin, permIdx_inverse_right m.setInfo_unique (m.set_cl p)] at h; exact h.symm

private theorem generatedMem_permEquiv {p : GroupPerm sizes} (hp : GeneratedMem m.gens p) :
    m.PermEquiv p := by
  induction hp with
  | identity => exact m.permEquiv_identity
  | gen fp hmem hvalid =>
    have hall := List.all_eq_true.mp m.gensEquiv fp hmem
    simp only [hvalid, ↓reduceDIte] at hall
    exact m.permEquivOk_sound hall
  | comp _ _ ihp ihq => exact m.permEquiv_then ihp ihq
  | inverse _ ih => exact m.permEquiv_inverse ih

/- ===========================================================================
   6. State, Recursive Layout, Mask, MonoGuard, Measure, and Step Equivariance
   =========================================================================== -/

private theorem renameSlotState_identity (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    m.renameSlotState GroupPerm.identity s = s := by
  have hid : (GroupPerm.identity : GroupPerm sizes).inverse = GroupPerm.identity := GroupPerm.ext fun _ _ => rfl
  apply Prod.ext
  · funext i; simp only [renameSlotState]; rw [hid, permIdx_identity m.phaseInfo_unique]
  · apply Prod.ext
    · funext j; simp only [renameSlotState]; rw [hid, permIdx_identity m.dataInfo_unique, renameVal_identity]
    · apply Prod.ext
      · funext k; simp only [renameSlotState]; rw [hid, permIdx_identity m.natInfo_unique]
      · funext l; simp only [renameSlotState]; rw [hid, permIdx_identity m.setInfo_unique, SetVal.rename_identity]

private theorem renameSlotState_then (p q : GroupPerm sizes)
    (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    m.renameSlotState (p.then q) s = m.renameSlotState q (m.renameSlotState p s) := by
  have hinv : (p.then q).inverse = q.inverse.then p.inverse := GroupPerm.ext fun _ _ => rfl
  apply Prod.ext
  · funext i; simp only [renameSlotState]
    rw [hinv, permIdx_then m.phaseInfo_unique (m.phase_cl q).2 (m.phase_cl p).2]
  · apply Prod.ext
    · funext j; simp only [renameSlotState]
      rw [hinv, permIdx_then m.dataInfo_unique (m.data_cl q).2 (m.data_cl p).2, renameVal_then]
    · apply Prod.ext
      · funext k; simp only [renameSlotState]
        rw [hinv, permIdx_then m.natInfo_unique (m.nat_cl q).2 (m.nat_cl p).2]
      · funext l; simp only [renameSlotState]
        rw [hinv, permIdx_then m.setInfo_unique (m.set_cl q).2 (m.set_cl p).2, SetVal.rename_then]

private theorem renameSlotState_inverse (p : GroupPerm sizes)
    (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    m.renameSlotState p.inverse (m.renameSlotState p s) = s := by
  have hinv : p.inverse.inverse = p := GroupPerm.ext fun _ _ => rfl
  apply Prod.ext
  · funext i; simp only [renameSlotState]; rw [hinv, permIdx_inverse m.phaseInfo_unique (m.phase_cl p)]
  · apply Prod.ext
    · funext j; simp only [renameSlotState]; rw [hinv, permIdx_inverse m.dataInfo_unique (m.data_cl p), renameVal_inverse]
    · apply Prod.ext
      · funext k; simp only [renameSlotState]; rw [hinv, permIdx_inverse m.natInfo_unique (m.nat_cl p)]
      · funext l; simp only [renameSlotState]; rw [hinv, permIdx_inverse m.setInfo_unique (m.set_cl p), SetVal.rename_inverse]

private theorem phaseValid_rename {p : GroupPerm sizes} (hp : m.PermEquiv p)
    (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    m.phaseValid (m.renameSlotState p s) ↔ m.phaseValid s := by
  have hpInv := m.permEquiv_inverse hp
  constructor
  · intro h i
    have hi := h (permIdx m.phaseInfo p i)
    simp only [renameSlotState, permIdx_inverse m.phaseInfo_unique (m.phase_cl p)] at hi
    rwa [hp.phaseAtomId_eq] at hi
  · intro h i
    simp only [renameSlotState]
    rw [← hpInv.phaseAtomId_eq i]
    exact h (permIdx m.phaseInfo p.inverse i)

private theorem evalSlotRef_rename {p : GroupPerm sizes} (hp : m.PermEquiv p)
    (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) (sr : SlotRef PCount DCount NCount SCount) :
    m.evalSlotRef (m.renameSlotState p s) (permSlotRef m.phaseInfo m.dataInfo m.natInfo m.setInfo p sr) =
      renameVal p (m.evalSlotRef s sr) := by
  cases sr with
  | phase i =>
    simp only [permSlotRef, evalSlotRef, renameSlotState]
    rw [hp.phaseAtomId_eq, permIdx_inverse m.phaseInfo_unique (m.phase_cl p)]
    cases m.phaseAtomId i (s.1 i) with
    | some aid => exact (Val.rename_atom p (m.ops.atomVal aid)).symm
    | none => exact (Val.rename_err (A := A) p).symm
  | data j =>
    simp only [permSlotRef, evalSlotRef, renameSlotState]
    rw [permIdx_inverse m.dataInfo_unique (m.data_cl p)]
  | nat k =>
    simp only [permSlotRef, evalSlotRef, renameSlotState]
    rw [permIdx_inverse m.natInfo_unique (m.nat_cl p), Val.rename_atom]
  | set l =>
    simp only [permSlotRef, evalSlotRef, renameSlotState, SetVal.rename]
    rw [permIdx_inverse m.setInfo_unique (m.set_cl p)]

private theorem embedLayout_rename {p : GroupPerm sizes} (hp : m.PermEquiv p)
    (s : SlotState sizes A PCount PhaseCount DCount NCount SCount)
    {vl₁ vl₂ : VarLayout sizes PCount DCount NCount SCount}
    (heq : VarLayoutPermEquiv m.phaseInfo m.dataInfo m.natInfo m.setInfo p vl₁ vl₂) :
    m.embedLayout (m.renameSlotState p s) vl₂ = renameVal p (m.embedLayout s vl₁) := by
  match vl₁, vl₂ with
  | .scalar sr₁, .scalar sr₂ =>
    unfold VarLayoutPermEquiv at heq
    unfold embedLayout
    rw [← heq]; exact m.evalSlotRef_rename hp s sr₁
  | .map es₁, .map es₂ =>
    unfold VarLayoutPermEquiv at heq
    unfold embedLayout
    rw [Val.rename_fn, List.map_map, Val.fn_eq_iff]
    intro kv; simp only [List.mem_map, Function.comp_apply]
    constructor
    · rintro ⟨⟨e₂, he₂⟩, _, rfl⟩
      obtain ⟨e₁, he₁, hmk, hveq⟩ := heq.2 e₂ he₂
      refine ⟨⟨e₁, he₁⟩, List.mem_attach _ _, Prod.ext ?_ ?_⟩
      · rw [hmk, ← MapKey.toVal_rename, MapKey.rename_right]
      · exact (embedLayout_rename hp s hveq).symm
    · rintro ⟨⟨e₁, he₁⟩, _, rfl⟩
      obtain ⟨e₂, he₂, hmk, hveq⟩ := heq.1 e₁ he₁
      refine ⟨⟨e₂, he₂⟩, List.mem_attach _ _, Prod.ext ?_ ?_⟩
      · rw [hmk, MapKey.toVal_rename]
      · exact embedLayout_rename hp s hveq
  | .scalar _, .map _ | .map _, .scalar _ => unfold VarLayoutPermEquiv at heq; exact False.elim heq
termination_by sizeOf vl₁
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem he₁
    cases e₁; simp_all; omega

private theorem embedState_rename {p : GroupPerm sizes} (hmem : GeneratedMem m.gens p)
    (hp : m.PermEquiv p) (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    m.embedState (m.renameSlotState p s) = renameState p (m.embedState s) := by
  have hfix : fixesConsts consts p = true := generatedMem_fixesConsts m.gensValid hmem
  funext x
  cases x with
  | inr c =>
    simp only [embedState, renameState]
    exact (fixesConsts_toVal m.ops hfix (List.getElem_mem c.isLt)).symm
  | inl v =>
    exact m.embedLayout_rename hp s (hp.layoutEq v)

private theorem actKeys_rename {p : GroupPerm sizes} (hp : m.PermEquiv p) (a : Fin ActCount) :
    m.actKeys (permIdx m.actInfo p a) = (m.actKeys a).map p.toFun := by
  unfold actKeys
  rw [info_permIdx m.actInfo_unique hp.actClosed.1 a]
  cases m.actInfo a <;> rfl

private theorem setKeys_rename {p : GroupPerm sizes} (l : Fin SCount) :
    m.setKeys (permIdx m.setInfo p l) = (m.setKeys l).map p.toFun := by
  unfold setKeys
  rw [info_permIdx m.setInfo_unique (m.set_cl p).1 l]
  cases m.setInfo l <;> rfl

private theorem maskState_rename {p : GroupPerm sizes} (hp : m.PermEquiv p)
    (a : Fin ActCount) (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    m.toSlotModel.maskState (permIdx m.actInfo p a) (m.renameSlotState p s) =
      m.renameSlotState p (m.toSlotModel.maskState a s) := by
  unfold SlotModel.maskState
  apply Prod.ext
  · funext i
    simp only [SlotModel.maskPhase, renameSlotState, Model.toSlotModel]
    have hr : m.spec.readsPhase (permIdx m.actInfo p a) i =
        m.spec.readsPhase a (permIdx m.phaseInfo p.inverse i) := by
      have h := hp.readsPhase_eq a (permIdx m.phaseInfo p.inverse i)
      rwa [permIdx_inverse_right m.phaseInfo_unique (m.phase_cl p)] at h
    simp only [hr]
    rfl
  · apply Prod.ext
    · funext j
      simp only [SlotModel.maskData, renameSlotState, Model.toSlotModel]
      have hr : m.spec.readsData (permIdx m.actInfo p a) j =
          m.spec.readsData a (permIdx m.dataInfo p.inverse j) := by
        have h := hp.readsData_eq a (permIdx m.dataInfo p.inverse j)
        rwa [permIdx_inverse_right m.dataInfo_unique (m.data_cl p)] at h
      simp only [hr]
      by_cases h : m.spec.readsData a (permIdx m.dataInfo p.inverse j) = true
      · simp only [h, ite_true]
      · simp only [h, Bool.false_eq_true, ite_false]; exact (Val.rename_err (A := A) p).symm
    · apply Prod.ext
      · funext k
        simp only [maskNat, renameSlotState, Model.toSlotModel]
        have hr : m.spec.readsNat (permIdx m.actInfo p a) k =
            m.spec.readsNat a (permIdx m.natInfo p.inverse k) := by
          have h := hp.readsNat_eq a (permIdx m.natInfo p.inverse k)
          rwa [permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h
        simp only [hr]
        rfl
      · funext l
        simp only [SlotModel.maskSet, renameSlotState, Model.toSlotModel]
        have hr : m.spec.readsSet (permIdx m.actInfo p a) l =
            m.spec.readsSet a (permIdx m.setInfo p.inverse l) := by
          have h := hp.readsSet_eq a (permIdx m.setInfo p.inverse l)
          rwa [permIdx_inverse_right m.setInfo_unique (m.set_cl p)] at h
        simp only [hr]
        by_cases h : m.spec.readsSet a (permIdx m.setInfo p.inverse l) = true
        · simp only [h, ite_true]
        · simp only [h, Bool.false_eq_true, ite_false]; exact (SetVal.rename_empty p).symm

private theorem evalSymMonoGuard_rename {p : GroupPerm sizes} (hmem : GeneratedMem m.gens p)
    (hp : m.PermEquiv p) (a : Fin ActCount)
    (ms s : SlotState sizes A PCount PhaseCount DCount NCount SCount) (env : Env sizes A)
    (g : SymMonoGuard SCount) :
    (m.evalSymMonoGuard (m.renameSlotState p ms) (renameEnv p env)
        (permSymMonoGuard (permIdx m.setInfo p) g)).eval SetVal.mem
        (m.toSlotModel.maskSet (m.spec.monoReadsSet (permIdx m.actInfo p a)) (m.renameSlotState p s).2.2.2) ↔
    (m.evalSymMonoGuard ms env g).eval SetVal.mem
        (m.toSlotModel.maskSet (m.spec.monoReadsSet a) s.2.2.2) := by
  have hmaskSet : ∀ l : Fin SCount,
      m.toSlotModel.maskSet (m.spec.monoReadsSet (permIdx m.actInfo p a)) (m.renameSlotState p s).2.2.2
        (permIdx m.setInfo p l) =
      SetVal.rename p (m.toSlotModel.maskSet (m.spec.monoReadsSet a) s.2.2.2 l) := by
    intro l
    simp only [SlotModel.maskSet, renameSlotState, Model.toSlotModel, hp.monoReadsSet_eq a l,
      permIdx_inverse m.setInfo_unique (m.set_cl p) l]
    split
    · rfl
    · exact (SetVal.rename_empty p).symm
  have hemb := m.embedState_rename hmem hp ms
  induction g with
  | truth => exact Iff.rfl
  | mem l eid =>
    simp only [permSymMonoGuard, evalSymMonoGuard, MonoGuard.eval, hmaskSet l, hemb, evalExpr_equivariant]
    exact SetVal.mem_rename p _ _
  | some l fid =>
    simp only [permSymMonoGuard, evalSymMonoGuard, MonoGuard.eval, hmaskSet l, hemb]
    constructor
    · rintro ⟨x, hm, hf⟩
      refine ⟨renameVal p.inverse x, ?_, ?_⟩
      · have h := (SetVal.mem_rename p (renameVal p.inverse x) _).mp (by rwa [renameVal_right])
        exact h
      · have h := evalForm_equivariant p m.ops (m.embedState ms) (m.embedState ms) (push env (renameVal p.inverse x)) (m.monoForms fid)
        rw [renameEnv_push, renameVal_right] at h
        exact h.mp hf
    · rintro ⟨x, hm, hf⟩
      refine ⟨renameVal p x, (SetVal.mem_rename p x _).mpr hm, ?_⟩
      have h := evalForm_equivariant p m.ops (m.embedState ms) (m.embedState ms) (push env x) (m.monoForms fid)
      rw [renameEnv_push] at h
      exact h.mpr hf
  | subset spid l =>
    simp only [permSymMonoGuard, evalSymMonoGuard, MonoGuard.eval, hmaskSet l, hemb]
    constructor
    · intro hall x hx
      have hx' : evalSetPred m.ops (renameState p (m.embedState ms)) (renameState p (m.embedState ms))
          (renameEnv p env) (m.monoSetPreds spid) (renameVal p x) :=
        (evalSetPred_equivariant p m.ops _ _ _ _ _).mpr hx
      exact (SetVal.mem_rename p x _).mp (hall (renameVal p x) hx')
    · intro hall x hx
      have hx' : evalSetPred m.ops (m.embedState ms) (m.embedState ms) env (m.monoSetPreds spid) (renameVal p.inverse x) := by
        have h := evalSetPred_equivariant p m.ops (m.embedState ms) (m.embedState ms) env (m.monoSetPreds spid) (renameVal p.inverse x)
        rw [renameVal_right] at h; exact h.mp hx
      have hm := (SetVal.mem_rename p (renameVal p.inverse x) _).mpr (hall _ hx')
      rwa [renameVal_right] at hm
  | cardGe l fid k =>
    simp only [permSymMonoGuard, evalSymMonoGuard, MonoGuard.eval, hmaskSet l, hemb]
    constructor
    · rintro ⟨xs, hnd, hlen, hall⟩
      refine ⟨xs.map (renameVal p.inverse), ?_, by simpa using hlen, ?_⟩
      · exact List.Pairwise.map (renameVal p.inverse)
          (fun a b hne heq => hne (by have := congrArg (renameVal p) heq; rwa [renameVal_right, renameVal_right] at this)) hnd
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have ⟨hm, hf⟩ := hall x hx
        refine ⟨(SetVal.mem_rename p (renameVal p.inverse x) _).mp (by rwa [renameVal_right]), ?_⟩
        have h := evalForm_equivariant p m.ops (m.embedState ms) (m.embedState ms) (push env (renameVal p.inverse x)) (m.monoForms fid)
        rw [renameEnv_push, renameVal_right] at h
        exact h.mp hf
    · rintro ⟨xs, hnd, hlen, hall⟩
      refine ⟨xs.map (renameVal p), ?_, by simpa using hlen, ?_⟩
      · exact List.Pairwise.map (renameVal p)
          (fun a b hne heq => hne (by have := congrArg (renameVal p.inverse) heq; rwa [renameVal_inverse, renameVal_inverse] at this)) hnd
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have ⟨hm, hf⟩ := hall x hx
        refine ⟨(SetVal.mem_rename p x _).mpr hm, ?_⟩
        have h := evalForm_equivariant p m.ops (m.embedState ms) (m.embedState ms) (push env x) (m.monoForms fid)
        rw [renameEnv_push] at h
        exact h.mpr hf
  | conj _ _ iha ihb =>
    simp only [permSymMonoGuard, evalSymMonoGuard, MonoGuard.eval]; exact and_congr iha ihb
  | disj _ _ iha ihb =>
    simp only [permSymMonoGuard, evalSymMonoGuard, MonoGuard.eval]; exact or_congr iha ihb

private theorem measure_rename {p : GroupPerm sizes} (hp : m.PermEquiv p)
    (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    m.toSlotModel.measure (m.renameSlotState p s) = m.toSlotModel.measure s := by
  have hpInv := m.permEquiv_inverse hp
  unfold SlotModel.measure
  have hP : foldlAdd (fun i => m.spec.phaseRank i ((m.renameSlotState p s).1 i)) (List.finRange PCount) =
      foldlAdd (fun i => m.spec.phaseRank i (s.1 i)) (List.finRange PCount) := by
    have hcongr : (fun i => m.spec.phaseRank i (s.1 (permIdx m.phaseInfo p.inverse i))) =
        (fun i => m.spec.phaseRank (permIdx m.phaseInfo p.inverse i) (s.1 (permIdx m.phaseInfo p.inverse i))) := by
      funext i; exact (hpInv.phaseRank_eq i _).symm
    change foldlAdd (fun i => m.spec.phaseRank i (s.1 (permIdx m.phaseInfo p.inverse i))) (List.finRange PCount) = _
    rw [hcongr]
    exact foldlAdd_bijection (fun i => m.spec.phaseRank i (s.1 i))
      (permIdx m.phaseInfo p.inverse) (permIdx m.phaseInfo p)
      (permIdx_inverse_right m.phaseInfo_unique (m.phase_cl p))
      (permIdx_inverse m.phaseInfo_unique (m.phase_cl p))
  have hN : foldlAdd (fun k => (m.spec.natMeasureKind k).eval ((m.renameSlotState p s).2.2.1 k)) (List.finRange NCount) =
      foldlAdd (fun k => (m.spec.natMeasureKind k).eval (s.2.2.1 k)) (List.finRange NCount) := by
    have hcongr : (fun k => (m.spec.natMeasureKind k).eval (s.2.2.1 (permIdx m.natInfo p.inverse k))) =
        (fun k => (m.spec.natMeasureKind (permIdx m.natInfo p.inverse k)).eval (s.2.2.1 (permIdx m.natInfo p.inverse k))) := by
      funext k; rw [hpInv.natMeasureKind_eq k]
    change foldlAdd (fun k => (m.spec.natMeasureKind k).eval (s.2.2.1 (permIdx m.natInfo p.inverse k))) (List.finRange NCount) = _
    rw [hcongr]
    exact foldlAdd_bijection (fun k => (m.spec.natMeasureKind k).eval (s.2.2.1 k))
      (permIdx m.natInfo p.inverse) (permIdx m.natInfo p)
      (permIdx_inverse_right m.natInfo_unique (m.nat_cl p))
      (permIdx_inverse m.natInfo_unique (m.nat_cl p))
  change foldlAdd (fun i => m.spec.phaseRank i ((m.renameSlotState p s).1 i)) (List.finRange PCount) +
    foldlAdd (fun k => (m.spec.natMeasureKind k).eval ((m.renameSlotState p s).2.2.1 k)) (List.finRange NCount) =
    foldlAdd (fun i => m.spec.phaseRank i (s.1 i)) (List.finRange PCount) +
    foldlAdd (fun k => (m.spec.natMeasureKind k).eval (s.2.2.1 k)) (List.finRange NCount)
  rw [hP, hN]

private theorem phaseAndNatGuards_rename {p : GroupPerm sizes} (hp : m.PermEquiv p)
    (a : Fin ActCount) (s : SlotState sizes A PCount PhaseCount DCount NCount SCount)
    (hpg : m.toSlotModel.phaseGuardHolds a s.1) (hng : m.toSlotModel.natGuardHolds a s.2.2.1) :
    m.toSlotModel.phaseGuardHolds (permIdx m.actInfo p a) (m.renameSlotState p s).1 ∧
    m.toSlotModel.natGuardHolds (permIdx m.actInfo p a) (m.renameSlotState p s).2.2.1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i ph hgp
    simp only [renameSlotState]
    have hgp0 : m.spec.guardPhase a (permIdx m.phaseInfo p.inverse i) = some ph := by
      have h := hp.guardPhase_eq a (permIdx m.phaseInfo p.inverse i)
      rw [permIdx_inverse_right m.phaseInfo_unique (m.phase_cl p)] at h; exact h.symm.trans hgp
    exact hpg.1 (permIdx m.phaseInfo p.inverse i) ph hgp0
  · intro i
    simp only [renameSlotState]
    have h := hp.guardPhaseAllow_eq a (permIdx m.phaseInfo p.inverse i) (s.1 (permIdx m.phaseInfo p.inverse i))
    rw [permIdx_inverse_right m.phaseInfo_unique (m.phase_cl p)] at h
    exact h.trans (hpg.2 (permIdx m.phaseInfo p.inverse i))
  · intro k
    simp only [renameSlotState]
    have hlo : m.spec.guardNatLo (permIdx m.actInfo p a) k = m.spec.guardNatLo a (permIdx m.natInfo p.inverse k) := by
      have h := hp.guardNatLo_eq a (permIdx m.natInfo p.inverse k)
      rwa [permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h
    have hhi : m.spec.guardNatHi (permIdx m.actInfo p a) k = m.spec.guardNatHi a (permIdx m.natInfo p.inverse k) := by
      have h := hp.guardNatHi_eq a (permIdx m.natInfo p.inverse k)
      rwa [permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h
    have hk := hng (permIdx m.natInfo p.inverse k)
    change m.spec.guardNatLo (permIdx m.actInfo p a) k ≤ s.2.2.1 (permIdx m.natInfo p.inverse k) ∧
      match m.spec.guardNatHi (permIdx m.actInfo p a) k with | none => True | some hi => s.2.2.1 (permIdx m.natInfo p.inverse k) ≤ hi
    rw [hlo, hhi]; exact hk

private theorem tauStep_rename {p : GroupPerm sizes} (hmem : GeneratedMem m.gens p)
    (hp : m.PermEquiv p) (t : Fin TauCount)
    (hlt : (permIdx m.actInfo p (m.tauAct t)).val < TauCount)
    (s u : SlotState sizes A PCount PhaseCount DCount NCount SCount)
    (ht : m.toSlotModel.tauStep t s u) :
    m.toSlotModel.tauStep ⟨(permIdx m.actInfo p (m.tauAct t)).val, hlt⟩
      (m.renameSlotState p s) (m.renameSlotState p u) := by
  let t' : Fin TauCount := ⟨(permIdx m.actInfo p (m.tauAct t)).val, hlt⟩
  have hta' : m.toSlotModel.tauAct t' = permIdx m.actInfo p (m.tauAct t) := Fin.ext rfl
  obtain ⟨⟨hpg, hngA, hng, htg, htm⟩, rfl⟩ := ht
  have hmask := m.maskState_rename hp (m.tauAct t) s
  have hemb := m.embedState_rename hmem hp (m.toSlotModel.maskState (m.tauAct t) s)
  have hkeys : envOfKeys (A := A) (m.actKeys (m.tauAct t')) = renameEnv p (envOfKeys (A := A) (m.actKeys (m.tauAct t))) := by
    have : m.tauAct t' = permIdx m.actInfo p (m.tauAct t) := Fin.ext rfl
    rw [this, m.actKeys_rename hp, renameEnv_envOfKeys]
  have ⟨hpg', hngA'⟩ := m.phaseAndNatGuards_rename hp (m.tauAct t) s hpg hngA
  refine ⟨⟨by rwa [hta'], by rwa [hta'], ?_, ?_, ?_⟩, ?_⟩
  · intro k
    have hngk := hng (permIdx m.natInfo p.inverse k)
    have hmk : m.spec.natMeasureKind k = m.spec.natMeasureKind (permIdx m.natInfo p.inverse k) := by
      have h := hp.natMeasureKind_eq (permIdx m.natInfo p.inverse k)
      rwa [permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h
    have hop : m.spec.tauNatOp t' k = m.spec.tauNatOp t (permIdx m.natInfo p.inverse k) := by
      have h := hp.tauNatOp_eq t hlt (permIdx m.natInfo p.inverse k)
      rwa [permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h
    change match m.spec.natMeasureKind k, m.spec.tauNatOp t' k with
      | .direct, .dec d => d ≤ (m.renameSlotState p s).2.2.1 k
      | .toBound b, .inc d => (m.renameSlotState p s).2.2.1 k + d ≤ b
      | _, _ => True
    rw [hmk, hop]; exact hngk
  · change evalForm m.ops
      (m.embedState (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)))
      (m.embedState (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)))
      (envOfKeys (m.actKeys (m.tauAct t'))) (m.tauGuardForms (m.tauGuardId t'))
    rw [hta', hmask, hemb, hkeys, hp.tauGuardId_eq t hlt]
    exact (evalForm_equivariant p m.ops _ _ _ _).mpr htg
  · change (m.evalSymMonoGuard (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s))
      (envOfKeys (m.actKeys (m.tauAct t'))) (m.tauMonoGuard t')).eval SetVal.mem
      (m.toSlotModel.maskSet (m.spec.monoReadsSet (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.2.2)
    rw [hta', hmask, hkeys, ← hp.tauMonoGuard_eq t hlt]
    exact (m.evalSymMonoGuard_rename hmem hp (m.tauAct t) _ s _ (m.tauMonoGuard t)).mpr htm
  · apply Prod.ext
    · funext i
      let i0 := permIdx m.phaseInfo p.inverse i
      have hw : m.spec.writesPhase (m.toSlotModel.tauAct t') i = m.spec.writesPhase (m.tauAct t) i0 := by
        have h := hp.writesPhase_eq (m.tauAct t) i0
        rw [permIdx_inverse_right m.phaseInfo_unique (m.phase_cl p)] at h; rw [hta']; exact h
      have hpe : m.spec.tauPhaseExpr t' i = m.spec.tauPhaseExpr t i0 := by
        have h := hp.tauPhaseExpr_eq t hlt i0
        rwa [permIdx_inverse_right m.phaseInfo_unique (m.phase_cl p)] at h
      simp only [renameSlotState, SlotModel.tauApply]
      change (if m.spec.writesPhase (m.tauAct t) i0 = true then _ else s.1 i0) =
        (if m.spec.writesPhase (m.toSlotModel.tauAct t') i = true then _ else s.1 i0)
      rw [hw]; split
      · change PhaseExpr.eval _ (m.spec.tauPhaseExpr t i0) = PhaseExpr.eval _ (m.spec.tauPhaseExpr t' i)
        rw [hpe]
        refine PhaseExpr.eval_congr _ _ (m.spec.tauPhaseExpr t i0) _ (hp.tauCondId_eq t hlt i0) ?_
        intro cid hcid
        have hcid' : m.tauCondId t' cid = m.tauCondId t cid := decide_eq_true_eq.mp hcid
        change evalForm m.ops _ _ (envOfKeys (m.actKeys (m.tauAct t))) (m.tauCondForms (m.tauCondId t cid)) ↔
          evalForm m.ops
            (m.embedState (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)))
            (m.embedState (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)))
            (envOfKeys (m.actKeys (m.tauAct t'))) (m.tauCondForms (m.tauCondId t' cid))
        rw [hta', hmask, hemb, hkeys, hcid']
        exact (evalForm_equivariant p m.ops _ _ _ _).symm
      · rfl
    · apply Prod.ext
      · funext j
        let j0 := permIdx m.dataInfo p.inverse j
        have hw : m.spec.writesData (m.toSlotModel.tauAct t') j = m.spec.writesData (m.tauAct t) j0 := by
          have h := hp.writesData_eq (m.tauAct t) j0
          rw [permIdx_inverse_right m.dataInfo_unique (m.data_cl p)] at h; rw [hta']; exact h
        simp only [renameSlotState, SlotModel.tauApply]
        change renameVal p (if m.spec.writesData (m.tauAct t) j0 = true then _ else s.2.1 j0) =
          (if m.spec.writesData (m.toSlotModel.tauAct t') j = true then _ else renameVal p (s.2.1 j0))
        rw [hw]
        by_cases hwt : m.spec.writesData (m.tauAct t) j0 = true
        · simp only [hwt, ite_true]
          have hdid : m.tauDataId t' j = m.tauDataId t j0 := by
            have h := hp.tauDataId_eq t hlt j0 hwt
            rwa [permIdx_inverse_right m.dataInfo_unique (m.data_cl p)] at h
          change renameVal p (evalExpr m.ops _ _ (envOfKeys (m.actKeys (m.tauAct t))) (m.tauDataExprs (m.tauDataId t j0))) =
            evalExpr m.ops
              (m.embedState (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)))
              (m.embedState (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)))
              (envOfKeys (m.actKeys (m.tauAct t'))) (m.tauDataExprs (m.tauDataId t' j))
          rw [hta', hmask, hemb, hkeys, hdid]
          exact (evalExpr_equivariant p m.ops _ _ _ _).symm
        · simp [hwt]
      · apply Prod.ext
        · funext k
          let k0 := permIdx m.natInfo p.inverse k
          have hw : m.spec.writesNat (m.toSlotModel.tauAct t') k = m.spec.writesNat (m.tauAct t) k0 := by
            have h := hp.writesNat_eq (m.tauAct t) k0
            rw [permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h; rw [hta']; exact h
          have hr : m.spec.readsNat (m.toSlotModel.tauAct t') k = m.spec.readsNat (m.tauAct t) k0 := by
            have h := hp.readsNat_eq (m.tauAct t) k0
            rw [permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h; rw [hta']; exact h
          have hop : m.spec.tauNatOp t' k = m.spec.tauNatOp t k0 := by
            have h := hp.tauNatOp_eq t hlt k0
            rwa [permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h
          simp only [renameSlotState, SlotModel.tauApply]
          change (if m.spec.writesNat (m.tauAct t) k0 = true then _ else s.2.2.1 k0) =
            (if m.spec.writesNat (m.toSlotModel.tauAct t') k = true then _ else s.2.2.1 k0)
          rw [hw]
          by_cases hwt : m.spec.writesNat (m.tauAct t) k0 = true
          · simp only [hwt, ite_true]
            change (match m.spec.tauNatOp t k0 with
              | .keep => s.2.2.1 k0
              | .dec d => (m.toSlotModel.maskState (m.tauAct t) s).2.2.1 k0 - d
              | .inc d => (m.toSlotModel.maskState (m.tauAct t) s).2.2.1 k0 + d
              | .other => m.toSlotModel.tauNatOther t (m.toSlotModel.maskState (m.tauAct t) s) k0) =
              (match m.spec.tauNatOp t' k with
              | .keep => s.2.2.1 k0
              | .dec d => (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)).2.2.1 k - d
              | .inc d => (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)).2.2.1 k + d
              | .other => m.toSlotModel.tauNatOther t' (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)) k)
            rw [hop]
            cases hopk : m.spec.tauNatOp t k0 with
            | keep => rfl
            | dec d =>
              change (if m.spec.readsNat (m.tauAct t) k0 = true then s.2.2.1 k0 else 0) - d =
                (if m.spec.readsNat (m.toSlotModel.tauAct t') k = true then s.2.2.1 k0 else 0) - d
              rw [hr]
            | inc d =>
              change (if m.spec.readsNat (m.tauAct t) k0 = true then s.2.2.1 k0 else 0) + d =
                (if m.spec.readsNat (m.toSlotModel.tauAct t') k = true then s.2.2.1 k0 else 0) + d
              rw [hr]
            | other =>
              have hnid : m.tauNatId t' k = m.tauNatId t k0 := by
                have h := hp.tauNatId_eq t hlt k0 hwt hopk
                rwa [permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h
              change valNat m.ops (evalExpr m.ops _ _ (envOfKeys (m.actKeys (m.tauAct t))) (m.tauNatExprs (m.tauNatId t k0))) =
                valNat m.ops (evalExpr m.ops
                  (m.embedState (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)))
                  (m.embedState (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)))
                  (envOfKeys (m.actKeys (m.tauAct t'))) (m.tauNatExprs (m.tauNatId t' k)))
              rw [hta', hmask, hemb, hkeys, hnid, evalExpr_equivariant, valNat_rename]
          · simp [hwt]
        · funext l
          let l0 := permIdx m.setInfo p.inverse l
          have hop : m.spec.setOp (m.toSlotModel.tauAct t') l = m.spec.setOp (m.tauAct t) l0 := by
            have h := hp.setOp_eq (m.tauAct t) l0
            rw [permIdx_inverse_right m.setInfo_unique (m.set_cl p)] at h; rw [hta']; exact h
          simp only [renameSlotState, SlotModel.tauApply]
          change SetVal.rename p (match m.spec.setOp (m.tauAct t) l0 with
              | .keep => s.2.2.2 l0
              | .union => SetVal.cup (s.2.2.2 l0) (m.toSlotModel.tauSetAdd t (m.toSlotModel.maskState (m.tauAct t) s) l0)
              | .other => m.toSlotModel.tauSetOther t (m.toSlotModel.maskState (m.tauAct t) s) l0) =
            (match m.spec.setOp (m.toSlotModel.tauAct t') l with
              | .keep => SetVal.rename p (s.2.2.2 l0)
              | .union => SetVal.cup (SetVal.rename p (s.2.2.2 l0)) (m.toSlotModel.tauSetAdd t' (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)) l)
              | .other => m.toSlotModel.tauSetOther t' (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)) l)
          rw [hop]
          cases hopl : m.spec.setOp (m.tauAct t) l0 with
          | keep => rfl
          | union =>
            have hsid : m.tauSetAddId t' l = m.tauSetAddId t l0 := by
              have h := hp.tauSetAddId_eq t hlt l0 hopl
              rwa [permIdx_inverse_right m.setInfo_unique (m.set_cl p)] at h
            rw [SetVal.rename_cup]
            apply congrArg (SetVal.cup (SetVal.rename p (s.2.2.2 l0)))
            change SetVal.rename p (SetVal.ofVal (evalExpr m.ops _ _ (envOfKeys (m.actKeys (m.tauAct t))) (m.tauSetAddExprs (m.tauSetAddId t l0)))) =
              SetVal.ofVal (evalExpr m.ops
                (m.embedState (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)))
                (m.embedState (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)))
                (envOfKeys (m.actKeys (m.tauAct t'))) (m.tauSetAddExprs (m.tauSetAddId t' l)))
            rw [SetVal.rename_ofVal, hta', hmask, hemb, hkeys, hsid, evalExpr_equivariant]
          | other =>
            have hsid : m.tauSetOtherId t' l = m.tauSetOtherId t l0 := by
              have h := hp.tauSetOtherId_eq t hlt l0 hopl
              rwa [permIdx_inverse_right m.setInfo_unique (m.set_cl p)] at h
            change SetVal.rename p (SetVal.ofVal (evalExpr m.ops _ _ (envOfKeys (m.actKeys (m.tauAct t))) (m.tauSetOtherExprs (m.tauSetOtherId t l0)))) =
              SetVal.ofVal (evalExpr m.ops
                (m.embedState (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)))
                (m.embedState (m.toSlotModel.maskState (m.toSlotModel.tauAct t') (m.renameSlotState p s)))
                (envOfKeys (m.actKeys (m.tauAct t'))) (m.tauSetOtherExprs (m.tauSetOtherId t' l)))
            rw [SetVal.rename_ofVal, hta', hmask, hemb, hkeys, hsid, evalExpr_equivariant]

private theorem nonTauStep_rename {p : GroupPerm sizes} (hmem : GeneratedMem m.gens p)
    (hp : m.PermEquiv p) (a : Fin ActCount)
    (s u : SlotState sizes A PCount PhaseCount DCount NCount SCount)
    (ha : m.toSlotModel.nonTauStep a s u) :
    m.toSlotModel.nonTauStep (permIdx m.actInfo p a) (m.renameSlotState p s) (m.renameSlotState p u) := by
  let a' := permIdx m.actInfo p a
  obtain ⟨⟨w, ws⟩, hpg, hngA, ⟨hwv, hlen, hguard⟩, hmono, rfl⟩ := ha
  have hmask := m.maskState_rename hp a s
  have hemb := m.embedState_rename hmem hp (m.toSlotModel.maskState a s)
  have hembW := m.embedState_rename hmem hp w
  have henv : pushList (envOfKeys (A := A) (m.actKeys a')) (ws.map (renameVal p)) =
      renameEnv p (pushList (envOfKeys (A := A) (m.actKeys a)) ws) := by
    rw [renameEnv_pushList, m.actKeys_rename hp, renameEnv_envOfKeys]
  have ⟨hpg', hngA'⟩ := m.phaseAndNatGuards_rename hp a s hpg hngA
  refine ⟨(m.renameSlotState p w, ws.map (renameVal p)), hpg', hngA',
    ⟨(m.phaseValid_rename hp w).mpr hwv, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.length_map, hlen, hp.actWitnessArity_eq a]
  · change evalForm m.ops
      (m.embedState (m.toSlotModel.maskState a' (m.renameSlotState p s)))
      (m.embedState (m.renameSlotState p w))
      (pushList (envOfKeys (m.actKeys a')) (ws.map (renameVal p))) (m.actForms (m.actFormId a'))
    rw [hmask, hemb, hembW, henv, hp.actFormId_eq a]
    exact (evalForm_equivariant p m.ops _ _ _ _).mpr hguard
  · change (m.evalSymMonoGuard (m.toSlotModel.maskState a' (m.renameSlotState p s))
      (pushList (envOfKeys (m.actKeys a')) (ws.map (renameVal p))) (m.actMonoGuard a')).eval SetVal.mem
      (m.toSlotModel.maskSet (m.spec.monoReadsSet a') (m.renameSlotState p s).2.2.2)
    rw [hmask, henv, ← hp.actMonoGuard_eq a]
    exact (m.evalSymMonoGuard_rename hmem hp a _ s _ (m.actMonoGuard a)).mpr hmono
  · apply Prod.ext
    · funext i
      let i0 := permIdx m.phaseInfo p.inverse i
      have hw : m.spec.writesPhase a' i = m.spec.writesPhase a i0 := by
        have h := hp.writesPhase_eq a i0
        rwa [permIdx_inverse_right m.phaseInfo_unique (m.phase_cl p)] at h
      simp only [renameSlotState]
      change (if m.spec.writesPhase a i0 = true then w.1 i0 else s.1 i0) =
        (if m.spec.writesPhase a' i = true then w.1 i0 else s.1 i0)
      rw [hw]
    · apply Prod.ext
      · funext j
        let j0 := permIdx m.dataInfo p.inverse j
        have hw : m.spec.writesData a' j = m.spec.writesData a j0 := by
          have h := hp.writesData_eq a j0
          rwa [permIdx_inverse_right m.dataInfo_unique (m.data_cl p)] at h
        simp only [renameSlotState]
        change renameVal p (if m.spec.writesData a j0 = true then w.2.1 j0 else s.2.1 j0) =
          (if m.spec.writesData a' j = true then renameVal p (w.2.1 j0) else renameVal p (s.2.1 j0))
        rw [hw]; split <;> rfl
      · apply Prod.ext
        · funext k
          let k0 := permIdx m.natInfo p.inverse k
          have hw : m.spec.writesNat a' k = m.spec.writesNat a k0 := by
            have h := hp.writesNat_eq a k0
            rwa [permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h
          simp only [renameSlotState]
          change (if m.spec.writesNat a k0 = true then w.2.2.1 k0 else s.2.2.1 k0) =
            (if m.spec.writesNat a' k = true then w.2.2.1 k0 else s.2.2.1 k0)
          rw [hw]
        · funext l
          let l0 := permIdx m.setInfo p.inverse l
          have hop : m.spec.setOp a' l = m.spec.setOp a l0 := by
            have h := hp.setOp_eq a l0
            rwa [permIdx_inverse_right m.setInfo_unique (m.set_cl p)] at h
          simp only [renameSlotState]
          change SetVal.rename p (match m.spec.setOp a l0 with
              | .keep => s.2.2.2 l0
              | .union => SetVal.cup (s.2.2.2 l0) (w.2.2.2 l0)
              | .other => w.2.2.2 l0) =
            (match m.spec.setOp a' l with
              | .keep => SetVal.rename p (s.2.2.2 l0)
              | .union => SetVal.cup (SetVal.rename p (s.2.2.2 l0)) (SetVal.rename p (w.2.2.2 l0))
              | .other => SetVal.rename p (w.2.2.2 l0))
          rw [hop]
          cases m.spec.setOp a l0
          · rfl
          · exact SetVal.rename_cup p _ _
          · rfl

private theorem reconstructViewState_rename {p : GroupPerm sizes} (hp : m.PermEquiv p)
    (vPhaseClass : Fin PCount → Fin PhaseCount → Nat)
    (vData : Fin DCount → Bool) (vNat : Fin NCount → Bool) (vSet : Fin SCount → Bool)
    (hP : ∀ i ph, vPhaseClass (permIdx m.phaseInfo p i) ph = vPhaseClass i ph)
    (hD : ∀ j, vData (permIdx m.dataInfo p j) = vData j)
    (hN : ∀ k, vNat (permIdx m.natInfo p k) = vNat k)
    (hS : ∀ l, vSet (permIdx m.setInfo p l) = vSet l)
    (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    m.reconstructViewState vPhaseClass (m.toSlotModel.projectView vPhaseClass vData vNat vSet (m.renameSlotState p s)) =
      m.renameSlotState p (m.reconstructViewState vPhaseClass (m.toSlotModel.projectView vPhaseClass vData vNat vSet s)) := by
  have hpInv := m.permEquiv_inverse hp
  apply Prod.ext
  · funext i
    let i0 := permIdx m.phaseInfo p.inverse i
    have hpa : m.phaseAtomId i = m.phaseAtomId i0 := funext fun ph => (hpInv.phaseAtomId_eq i ph).symm
    have hfn : vPhaseClass i = vPhaseClass i0 := funext fun ph => by
      have h := hP i0 ph; rwa [permIdx_inverse_right m.phaseInfo_unique (m.phase_cl p)] at h
    simp only [reconstructViewState, SlotModel.projectView, renameSlotState, classRep]
    change ((List.finRange PhaseCount).find? (fun ph => (m.phaseAtomId i ph).isSome && decide (vPhaseClass i ph = vPhaseClass i (s.1 i0)))).getD m.spec.defaultPhase =
      ((List.finRange PhaseCount).find? (fun ph => (m.phaseAtomId i0 ph).isSome && decide (vPhaseClass i0 ph = vPhaseClass i0 (s.1 i0)))).getD m.spec.defaultPhase
    rw [hpa, hfn]
  · apply Prod.ext
    · funext j
      let j0 := permIdx m.dataInfo p.inverse j
      have ho : vData j = vData j0 := by
        have h := hD j0; rwa [permIdx_inverse_right m.dataInfo_unique (m.data_cl p)] at h
      simp only [reconstructViewState, SlotModel.projectView, renameSlotState]
      change (if vData j = true then renameVal p (s.2.1 j0) else Val.err) =
        renameVal p (if vData j0 = true then s.2.1 j0 else Val.err)
      rw [ho]; split
      · rfl
      · exact (Val.rename_err (A := A) p).symm
    · apply Prod.ext
      · funext k
        let k0 := permIdx m.natInfo p.inverse k
        have ho : vNat k = vNat k0 := by
          have h := hN k0; rwa [permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h
        simp only [reconstructViewState, SlotModel.projectView, renameSlotState]
        change (if vNat k = true then s.2.2.1 k0 else 0) = (if vNat k0 = true then s.2.2.1 k0 else 0)
        rw [ho]
      · funext l
        let l0 := permIdx m.setInfo p.inverse l
        have ho : vSet l = vSet l0 := by
          have h := hS l0; rwa [permIdx_inverse_right m.setInfo_unique (m.set_cl p)] at h
        simp only [reconstructViewState, SlotModel.projectView, renameSlotState]
        change (if vSet l = true then SetVal.rename p (s.2.2.2 l0) else SetVal.empty) =
          SetVal.rename p (if vSet l0 = true then s.2.2.2 l0 else SetVal.empty)
        rw [ho]; split
        · rfl
        · exact (SetVal.rename_empty p).symm

private theorem safe_rename_of_equiv {p : GroupPerm sizes} (hmem : GeneratedMem m.gens p)
    (hp : m.PermEquiv p) (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    m.toSlotModel.concrete.safe (m.renameSlotState p s) ↔ m.toSlotModel.concrete.safe s := by
  have hobs := m.reconstructViewState_rename hp
    m.spec.obsPhaseClass m.spec.obsData m.spec.obsNat m.spec.obsSet
    hp.obsPhaseClass_eq hp.obsData_eq hp.obsNat_eq hp.obsSet_eq s
  have hembObs : m.embedState (m.reconstructViewState m.spec.obsPhaseClass (m.toSlotModel.obsView (m.renameSlotState p s))) =
      renameState p (m.embedState (m.reconstructViewState m.spec.obsPhaseClass (m.toSlotModel.obsView s))) := by
    change m.embedState (m.reconstructViewState m.spec.obsPhaseClass
      (m.toSlotModel.projectView m.spec.obsPhaseClass m.spec.obsData m.spec.obsNat m.spec.obsSet (m.renameSlotState p s))) = _
    rw [hobs, m.embedState_rename hmem hp]; rfl
  have hPlain : m.toSlotModel.observe (m.toSlotModel.obsView (m.renameSlotState p s)) ↔
      m.toSlotModel.observe (m.toSlotModel.obsView s) := by
    change evalForm m.ops _ _ emptyEnv m.obsForm ↔ evalForm m.ops _ _ emptyEnv m.obsForm
    rw [hembObs]
    have h := evalForm_equivariant p m.ops
      (m.embedState (m.reconstructViewState m.spec.obsPhaseClass (m.toSlotModel.obsView s)))
      (m.embedState (m.reconstructViewState m.spec.obsPhaseClass (m.toSlotModel.obsView s)))
      emptyEnv m.obsForm
    rwa [renameEnv_empty] at h
  have hAnti :
      (∀ l : Fin SCount, m.spec.antiMonoObsSet l = true →
        ∀ x : Val sizes A, SetVal.mem x ((m.renameSlotState p s).2.2.2 l) →
          m.toSlotModel.observeSetElem l (m.toSlotModel.obsView (m.renameSlotState p s)) x) ↔
      (∀ l : Fin SCount, m.spec.antiMonoObsSet l = true →
        ∀ x : Val sizes A, SetVal.mem x (s.2.2.2 l) →
          m.toSlotModel.observeSetElem l (m.toSlotModel.obsView s) x) := by
    constructor
    · intro hall l hl x hmemX
      have hl' : m.spec.antiMonoObsSet (permIdx m.setInfo p l) = true := (hp.antiMonoObsSet_eq l).trans hl
      have hmem' : SetVal.mem (renameVal p x) ((m.renameSlotState p s).2.2.2 (permIdx m.setInfo p l)) := by
        simp only [renameSlotState, permIdx_inverse m.setInfo_unique (m.set_cl p)]
        exact (SetVal.mem_rename p x _).mpr hmemX
      have hres := hall (permIdx m.setInfo p l) hl' (renameVal p x) hmem'
      change evalForm m.ops _ _ (push (envOfKeys (m.setKeys (permIdx m.setInfo p l))) (renameVal p x))
          (m.obsSetElemForms (m.obsSetElemId (permIdx m.setInfo p l))) at hres
      rw [hembObs, m.setKeys_rename, ← renameEnv_envOfKeys, ← renameEnv_push, hp.obsSetElemId_eq l] at hres
      exact (evalForm_equivariant p m.ops _ _ _ _).mp hres
    · intro hall l hl x hmemX
      let l0 := permIdx m.setInfo p.inverse l
      have hl0 : m.spec.antiMonoObsSet l0 = true := by
        have h := hp.antiMonoObsSet_eq l0
        rw [permIdx_inverse_right m.setInfo_unique (m.set_cl p)] at h
        exact h.symm.trans hl
      have hmem0 : SetVal.mem (renameVal p.inverse x) (s.2.2.2 l0) := by
        simp only [renameSlotState] at hmemX
        have h := (SetVal.mem_rename p (renameVal p.inverse x) (s.2.2.2 l0)).mp (by rwa [renameVal_right])
        exact h
      have hres := hall l0 hl0 (renameVal p.inverse x) hmem0
      have heqL : permIdx m.setInfo p l0 = l := permIdx_inverse_right m.setInfo_unique (m.set_cl p) l
      change evalForm m.ops _ _ (push (envOfKeys (m.setKeys l)) x) (m.obsSetElemForms (m.obsSetElemId l))
      rw [hembObs, ← heqL, m.setKeys_rename, ← renameEnv_envOfKeys, hp.obsSetElemId_eq l0]
      have h := evalForm_equivariant p m.ops
        (m.embedState (m.reconstructViewState m.spec.obsPhaseClass (m.toSlotModel.obsView s)))
        (m.embedState (m.reconstructViewState m.spec.obsPhaseClass (m.toSlotModel.obsView s)))
        (push (envOfKeys (m.setKeys l0)) (renameVal p.inverse x)) (m.obsSetElemForms (m.obsSetElemId l0))
      rw [renameEnv_push, renameVal_right] at h
      exact h.mpr hres
  exact and_congr hPlain hAnti

private theorem initSafe_rename_of_equiv {p : GroupPerm sizes} (hmem : GeneratedMem m.gens p)
    (hp : m.PermEquiv p) (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    m.toSlotModel.constrainedConcrete.initSafe (m.renameSlotState p s) ↔
      m.toSlotModel.constrainedConcrete.initSafe s := by
  change evalForm m.ops (m.embedState (m.renameSlotState p s)) (m.embedState (m.renameSlotState p s)) emptyEnv m.initObsForm ↔
    evalForm m.ops (m.embedState s) (m.embedState s) emptyEnv m.initObsForm
  rw [m.embedState_rename hmem hp]
  have h := evalForm_equivariant p m.ops (m.embedState s) (m.embedState s) emptyEnv m.initObsForm
  rwa [renameEnv_empty] at h

private theorem constraint_rename_of_equiv {p : GroupPerm sizes} (hmem : GeneratedMem m.gens p)
    (hp : m.PermEquiv p) (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    m.toSlotModel.constrainedConcrete.constraint (m.renameSlotState p s) ↔
      m.toSlotModel.constrainedConcrete.constraint s := by
  have hcons := m.reconstructViewState_rename hp
    m.spec.consPhaseClass m.spec.consData m.spec.consNat m.spec.consSet
    hp.consPhaseClass_eq hp.consData_eq hp.consNat_eq hp.consSet_eq s
  change evalForm m.ops
      (m.embedState (m.reconstructViewState m.spec.consPhaseClass
        (m.toSlotModel.projectView m.spec.consPhaseClass m.spec.consData m.spec.consNat m.spec.consSet (m.renameSlotState p s))))
      (m.embedState (m.reconstructViewState m.spec.consPhaseClass
        (m.toSlotModel.projectView m.spec.consPhaseClass m.spec.consData m.spec.consNat m.spec.consSet (m.renameSlotState p s))))
      emptyEnv m.constraintForm ↔
    evalForm m.ops
      (m.embedState (m.reconstructViewState m.spec.consPhaseClass
        (m.toSlotModel.projectView m.spec.consPhaseClass m.spec.consData m.spec.consNat m.spec.consSet s)))
      (m.embedState (m.reconstructViewState m.spec.consPhaseClass
        (m.toSlotModel.projectView m.spec.consPhaseClass m.spec.consData m.spec.consNat m.spec.consSet s)))
      emptyEnv m.constraintForm
  rw [hcons, m.embedState_rename hmem hp]
  have h := evalForm_equivariant p m.ops
    (m.embedState (m.reconstructViewState m.spec.consPhaseClass
      (m.toSlotModel.projectView m.spec.consPhaseClass m.spec.consData m.spec.consNat m.spec.consSet s)))
    (m.embedState (m.reconstructViewState m.spec.consPhaseClass
      (m.toSlotModel.projectView m.spec.consPhaseClass m.spec.consData m.spec.consNat m.spec.consSet s)))
    emptyEnv m.constraintForm
  rwa [renameEnv_empty] at h

private theorem actionConstraint_rename_of_equiv {p : GroupPerm sizes} (hmem : GeneratedMem m.gens p)
    (hp : m.PermEquiv p) (s t : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    m.toSlotModel.constrainedConcrete.actionConstraint (m.renameSlotState p s) (m.renameSlotState p t) ↔
      m.toSlotModel.constrainedConcrete.actionConstraint s t := by
  have hs := m.reconstructViewState_rename hp
    m.spec.actConsPhaseClass m.spec.actConsData m.spec.actConsNat m.spec.actConsSet
    hp.actConsPhaseClass_eq hp.actConsData_eq hp.actConsNat_eq hp.actConsSet_eq s
  have ht := m.reconstructViewState_rename hp
    m.spec.actConsPhaseClass m.spec.actConsData m.spec.actConsNat m.spec.actConsSet
    hp.actConsPhaseClass_eq hp.actConsData_eq hp.actConsNat_eq hp.actConsSet_eq t
  change evalForm m.ops
      (m.embedState (m.reconstructViewState m.spec.actConsPhaseClass
        (m.toSlotModel.projectView m.spec.actConsPhaseClass m.spec.actConsData m.spec.actConsNat m.spec.actConsSet (m.renameSlotState p s))))
      (m.embedState (m.reconstructViewState m.spec.actConsPhaseClass
        (m.toSlotModel.projectView m.spec.actConsPhaseClass m.spec.actConsData m.spec.actConsNat m.spec.actConsSet (m.renameSlotState p t))))
      emptyEnv m.actionConstraintForm ↔
    evalForm m.ops
      (m.embedState (m.reconstructViewState m.spec.actConsPhaseClass
        (m.toSlotModel.projectView m.spec.actConsPhaseClass m.spec.actConsData m.spec.actConsNat m.spec.actConsSet s)))
      (m.embedState (m.reconstructViewState m.spec.actConsPhaseClass
        (m.toSlotModel.projectView m.spec.actConsPhaseClass m.spec.actConsData m.spec.actConsNat m.spec.actConsSet t)))
      emptyEnv m.actionConstraintForm
  rw [hs, ht, m.embedState_rename hmem hp, m.embedState_rename hmem hp]
  have h := evalForm_equivariant p m.ops
    (m.embedState (m.reconstructViewState m.spec.actConsPhaseClass
      (m.toSlotModel.projectView m.spec.actConsPhaseClass m.spec.actConsData m.spec.actConsNat m.spec.actConsSet s)))
    (m.embedState (m.reconstructViewState m.spec.actConsPhaseClass
      (m.toSlotModel.projectView m.spec.actConsPhaseClass m.spec.actConsData m.spec.actConsNat m.spec.actConsSet t)))
    emptyEnv m.actionConstraintForm
  rwa [renameEnv_empty] at h

private theorem actionSafe_rename_of_equiv {p : GroupPerm sizes} (hmem : GeneratedMem m.gens p)
    (hp : m.PermEquiv p) (s t : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    m.toSlotModel.constrainedConcrete.actionSafe (m.renameSlotState p s) (m.renameSlotState p t) ↔
      m.toSlotModel.constrainedConcrete.actionSafe s t := by
  have hs := m.reconstructViewState_rename hp
    m.spec.actSafePhaseClass m.spec.actSafeData m.spec.actSafeNat m.spec.actSafeSet
    hp.actSafePhaseClass_eq hp.actSafeData_eq hp.actSafeNat_eq hp.actSafeSet_eq s
  have ht := m.reconstructViewState_rename hp
    m.spec.actSafePhaseClass m.spec.actSafeData m.spec.actSafeNat m.spec.actSafeSet
    hp.actSafePhaseClass_eq hp.actSafeData_eq hp.actSafeNat_eq hp.actSafeSet_eq t
  change evalForm m.ops
      (m.embedState (m.reconstructViewState m.spec.actSafePhaseClass
        (m.toSlotModel.projectView m.spec.actSafePhaseClass m.spec.actSafeData m.spec.actSafeNat m.spec.actSafeSet (m.renameSlotState p s))))
      (m.embedState (m.reconstructViewState m.spec.actSafePhaseClass
        (m.toSlotModel.projectView m.spec.actSafePhaseClass m.spec.actSafeData m.spec.actSafeNat m.spec.actSafeSet (m.renameSlotState p t))))
      emptyEnv m.actionObsForm ↔
    evalForm m.ops
      (m.embedState (m.reconstructViewState m.spec.actSafePhaseClass
        (m.toSlotModel.projectView m.spec.actSafePhaseClass m.spec.actSafeData m.spec.actSafeNat m.spec.actSafeSet s)))
      (m.embedState (m.reconstructViewState m.spec.actSafePhaseClass
        (m.toSlotModel.projectView m.spec.actSafePhaseClass m.spec.actSafeData m.spec.actSafeNat m.spec.actSafeSet t)))
      emptyEnv m.actionObsForm
  rw [hs, ht, m.embedState_rename hmem hp, m.embedState_rename hmem hp]
  have h := evalForm_equivariant p m.ops
    (m.embedState (m.reconstructViewState m.spec.actSafePhaseClass
      (m.toSlotModel.projectView m.spec.actSafePhaseClass m.spec.actSafeData m.spec.actSafeNat m.spec.actSafeSet s)))
    (m.embedState (m.reconstructViewState m.spec.actSafePhaseClass
      (m.toSlotModel.projectView m.spec.actSafePhaseClass m.spec.actSafeData m.spec.actSafeNat m.spec.actSafeSet t)))
    emptyEnv m.actionObsForm
  rwa [renameEnv_empty] at h

/- ===========================================================================
   7. OrbitQuotient + Composed Unconstrained & Constrained Confluence Theorems
   =========================================================================== -/

private theorem tauAll_rename (p : GroupPerm sizes) (hmem : GeneratedMem m.gens p)
    (s u : SlotState sizes A PCount PhaseCount DCount NCount SCount) (h : m.toSlotModel.tauAll s u) :
    m.toSlotModel.tauAll (m.renameSlotState p s) (m.renameSlotState p u) := by
  have hp := m.generatedMem_permEquiv hmem
  obtain ⟨t, ht⟩ := h
  have hlt : (permIdx m.actInfo p (m.tauAct t)).val < TauCount := (hp.tauClosed _).mpr t.isLt
  exact ⟨⟨(permIdx m.actInfo p (m.tauAct t)).val, hlt⟩, m.tauStep_rename hmem hp t hlt s u ht⟩

private theorem next_rename (p : GroupPerm sizes) (hmem : GeneratedMem m.gens p)
    (s u : SlotState sizes A PCount PhaseCount DCount NCount SCount) (h : m.toSlotModel.concrete.next s u) :
    m.toSlotModel.concrete.next (m.renameSlotState p s) (m.renameSlotState p u) := by
  have hp := m.generatedMem_permEquiv hmem
  obtain ⟨a, ha⟩ := h
  refine ⟨permIdx m.actInfo p a, ?_⟩
  unfold SlotModel.actionStep at ha ⊢
  split at ha
  · rename_i hlt
    have hlt' : (permIdx m.actInfo p a).val < TauCount := (hp.tauClosed a).mpr hlt
    simp only [hlt', ↓reduceDIte]
    have hta : m.tauAct ⟨a.val, hlt⟩ = a := Fin.ext rfl
    have hlt'' : (permIdx m.actInfo p (m.tauAct ⟨a.val, hlt⟩)).val < TauCount := by rw [hta]; exact hlt'
    have hstep := m.tauStep_rename hmem hp ⟨a.val, hlt⟩ hlt'' s u ha
    have hfin : (⟨(permIdx m.actInfo p (m.tauAct ⟨a.val, hlt⟩)).val, hlt''⟩ : Fin TauCount) =
        ⟨(permIdx m.actInfo p a).val, hlt'⟩ := by apply Fin.ext; simp [hta]
    rwa [hfin] at hstep
  · rename_i hnlt
    have hnlt' : ¬ (permIdx m.actInfo p a).val < TauCount := fun h => hnlt ((hp.tauClosed a).mp h)
    simp only [hnlt', ↓reduceDIte]
    exact m.nonTauStep_rename hmem hp a s u ha

private theorem measure_rename_gen (p : GroupPerm sizes) (hmem : GeneratedMem m.gens p)
    (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    m.toSlotModel.measure (m.renameSlotState p s) = m.toSlotModel.measure s :=
  m.measure_rename (m.generatedMem_permEquiv hmem) s

/-- Constrained concrete system of `m.toSlotModel`. -/
def constrainedConcrete : ConstrainedSystem (SlotState sizes A PCount PhaseCount DCount NCount SCount) :=
  m.toSlotModel.constrainedConcrete

/-- Subgroup `OrbitQuotient` over `SlotState` for `generatedSubgroup m.gens`. -/
def orbitQuotient : OrbitQuotient sizes (SlotState sizes A PCount PhaseCount DCount NCount SCount) where
  subgroup := generatedSubgroup m.gens
  system := m.constrainedConcrete
  rename := m.renameSlotState
  rename_identity := m.renameSlotState_identity
  rename_then := m.renameSlotState_then
  rename_inverse := m.renameSlotState_inverse
  next_rename := m.next_rename
  safe_rename := fun _p hp s => m.safe_rename_of_equiv hp (m.generatedMem_permEquiv hp) s
  initSafe_rename := fun _p hp s => m.initSafe_rename_of_equiv hp (m.generatedMem_permEquiv hp) s
  constraint_rename := fun _p hp s => m.constraint_rename_of_equiv hp (m.generatedMem_permEquiv hp) s
  actionConstraint_rename := fun _p hp s t => m.actionConstraint_rename_of_equiv hp (m.generatedMem_permEquiv hp) s t
  actionSafe_rename := fun _p hp s t => m.actionSafe_rename_of_equiv hp (m.generatedMem_permEquiv hp) s t

def concrete : System (SlotState sizes A PCount PhaseCount DCount NCount SCount) := m.toSlotModel.concrete
def quotient : System (Quotient m.orbitQuotient.setoid) := m.orbitQuotient.reduced
def constrainedQuotient : ConstrainedSystem (Quotient m.orbitQuotient.setoid) := m.orbitQuotient.constrainedReduced
def project (s : SlotState sizes A PCount PhaseCount DCount NCount SCount) : Quotient m.orbitQuotient.setoid :=
  m.orbitQuotient.symProject s
def SlotOrbit (s t : SlotState sizes A PCount PhaseCount DCount NCount SCount) : Prop :=
  m.orbitQuotient.Orbit s t
def tauAll : SlotState sizes A PCount PhaseCount DCount NCount SCount →
    SlotState sizes A PCount PhaseCount DCount NCount SCount → Prop :=
  m.toSlotModel.tauAll
def tauPrio : SlotState sizes A PCount PhaseCount DCount NCount SCount →
    SlotState sizes A PCount PhaseCount DCount NCount SCount → Prop :=
  m.toSlotModel.tauPrio
def measure : SlotState sizes A PCount PhaseCount DCount NCount SCount → Nat :=
  m.toSlotModel.measure
def tauAllQ : Quotient m.orbitQuotient.setoid → Quotient m.orbitQuotient.setoid → Prop :=
  ConfluenceSymRule.tauAllQ m.orbitQuotient m.tauAll
def tauPrioQ (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    Quotient m.orbitQuotient.setoid → Quotient m.orbitQuotient.setoid → Prop :=
  ConfluenceSymRule.tauPrioQ m.orbitQuotient m.tauPrio rep
def measureQ : Quotient m.orbitQuotient.setoid → Nat :=
  ConfluenceSymRule.measureQ m.orbitQuotient m.measure m.measure_rename_gen
def reduced (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    System (Quotient m.orbitQuotient.setoid) :=
  ConfluenceRule.reduced m.quotient (m.tauPrioQ rep)
def constrainedReduced (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    ConstrainedSystem (Quotient m.orbitQuotient.setoid) :=
  ConfluenceSymRule.composedConstrainedReduced m.orbitQuotient m.tauPrio rep

theorem symmetry_certificate : Certificate m.concrete m.quotient m.project :=
  m.orbitQuotient.symmetry_certificate

theorem symmetry_constrained_certificate :
    ConstrainedCertificate m.constrainedConcrete m.constrainedQuotient m.project :=
  m.orbitQuotient.symmetry_constrained_certificate

theorem confluence_certificate : ConfluenceCert m.concrete m.tauAll m.tauPrio m.measure :=
  m.toSlotModel.certificate

theorem constrained_confluence_certificate :
    ConstrainedConfluenceCert m.constrainedConcrete m.tauAll m.tauPrio m.measure :=
  m.toSlotModel.constrainedCertificate

theorem quotient_confluence_certificate
    (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount SCount)
    (hRep : ∀ q, m.project (rep q) = q) :
    ConfluenceCert m.quotient m.tauAllQ (m.tauPrioQ rep) m.measureQ :=
  confluence_on_orbit_quotient m.orbitQuotient m.toSlotModel.certificate
    m.tauAll_rename m.measure_rename_gen rep hRep

theorem optimization_correct
    (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount SCount)
    (hRep : ∀ q, m.project (rep q) = q) :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ q, Reachable (m.reduced rep) q → (m.reduced rep).safe q) :=
  composed_safety_iff m.orbitQuotient m.toSlotModel.certificate
    m.tauAll_rename m.measure_rename_gen rep hRep

theorem specification_correct
    (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount SCount)
    (hRep : ∀ q, m.project (rep q) = q) :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ q, Reachable (withStuttering (m.reduced rep)) q → (m.reduced rep).safe q) :=
  composed_specification_iff m.orbitQuotient m.toSlotModel.certificate
    m.tauAll_rename m.measure_rename_gen rep hRep

theorem counterexample_lifts
    (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount SCount)
    (hRep : ∀ q, m.project (rep q) = q)
    {q : Quotient m.orbitQuotient.setoid}
    (hr : Reachable (m.reduced rep) q) (bad : ¬ (m.reduced rep).safe q) :
    ∃ s, Reachable m.concrete s ∧ m.project s = q ∧ ¬ m.concrete.safe s :=
  composed_counterexample_lifts m.orbitQuotient m.toSlotModel.certificate
    m.tauAll_rename m.measure_rename_gen rep hRep hr bad

theorem deadlock_preserved
    (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount SCount)
    (hRep : ∀ q, m.project (rep q) = q) :
    (∃ s, Reachable m.concrete s ∧ ¬ ∃ t, m.concrete.next s t) ↔
    (∃ q, Reachable (m.reduced rep) q ∧ ¬ ∃ r, (m.reduced rep).next q r) :=
  composed_deadlock_iff m.orbitQuotient m.toSlotModel.certificate
    m.tauAll_rename m.measure_rename_gen rep hRep

theorem constrained_optimization_correct
    (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount SCount)
    (hRep : ∀ q, m.project (rep q) = q) :
    ConstrainedSafe m.constrainedConcrete ↔ ConstrainedSafe (m.constrainedReduced rep) :=
  composed_constrained_safety_iff m.orbitQuotient m.toSlotModel.constrainedCertificate
    m.tauAll_rename m.measure_rename_gen rep hRep

theorem constrained_init_counterexample_lifts
    (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount SCount)
    {q : Quotient m.orbitQuotient.setoid}
    (hq : (m.constrainedReduced rep).initial q)
    (bad : ¬ ((m.constrainedReduced rep).safe q ∧ (m.constrainedReduced rep).initSafe q)) :
    ∃ s, m.constrainedConcrete.initial s ∧ m.project s = q ∧
      ¬ (m.constrainedConcrete.safe s ∧ m.constrainedConcrete.initSafe s) :=
  composed_constrained_init_counterexample_lifts m.orbitQuotient rep hq bad

theorem constrained_step_counterexample_lifts
    (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount SCount)
    (hRep : ∀ q, m.project (rep q) = q)
    {q r : Quotient m.orbitQuotient.setoid}
    (hq : AdmittedReachable (m.constrainedReduced rep) q)
    (hqr : (m.constrainedReduced rep).next q r)
    (bad : ¬ ((m.constrainedReduced rep).safe r ∧ (m.constrainedReduced rep).actionSafe q r)) :
    ∃ s t, AdmittedReachable m.constrainedConcrete s ∧ m.constrainedConcrete.next s t ∧
      m.project s = q ∧ m.project t = r ∧
      ¬ (m.constrainedConcrete.safe t ∧ m.constrainedConcrete.actionSafe s t) :=
  composed_constrained_step_counterexample_lifts m.orbitQuotient m.toSlotModel.constrainedCertificate
    rep hRep hq hqr bad

theorem admitted_deadlock_preserved
    (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount SCount)
    (hRep : ∀ q, m.project (rep q) = q) :
    (∃ s, AdmittedReachable m.constrainedConcrete s ∧ ¬ ∃ t, m.constrainedConcrete.next s t) ↔
    (∃ q, AdmittedReachable (m.constrainedReduced rep) q ∧ ¬ ∃ r, (m.constrainedReduced rep).next q r) :=
  composed_constrained_deadlock_iff m.orbitQuotient m.toSlotModel.constrainedCertificate
    m.tauAll_rename m.measure_rename_gen rep hRep

theorem orbit_key_equivalent (s t : SlotState sizes A PCount PhaseCount DCount NCount SCount) :
    m.project s = m.project t ↔ m.SlotOrbit s t :=
  m.orbitQuotient.orbit_key_equivalent s t

end Model
end
end TlxOptimization.ConfluenceSymRule

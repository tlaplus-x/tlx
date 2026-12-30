/- Well-founded tau-confluence and Lipton right-mover action prioritization for
   both unconstrained (`System State`) and constrained (`ConstrainedSystem State`)
   safety, supporting multi-dimensional flattened Phase/Data/Nat/Set slots,
   associative-commutative `SetUnion` writes, upward-monotone set guards, and
   anti-monotone set invariants without assuming diamond, termination, or
   observation-preservation obligations as premises. -/
set_option autoImplicit false
namespace TlxOptimization.ConfluenceRule
open TlxOptimization
noncomputable section

/-- Reduced transition relation: when any prioritized tau step is enabled at `s`,
    explore only `tauPrio s`; otherwise explore the original `next s`. -/
def nextRed {S : Type} (next tauPrio : S → S → Prop) (s t : S) : Prop :=
  @_root_.ite Prop (∃ u, tauPrio s u) (Classical.propDecidable _) (tauPrio s t) (next s t)

/-- Transition system obtained by prioritizing `tauPrio` over `m.next`. -/
def reduced {S : Type} (m : System S) (tauPrio : S → S → Prop) : System S where
  initial := m.initial
  next := nextRed m.next tauPrio
  safe := m.safe

/-- Constrained transition system obtained by prioritizing `tauPrio` over `m.next`. -/
def reducedConstrained {S : Type} (m : ConstrainedSystem S) (tauPrio : S → S → Prop) : ConstrainedSystem S where
  toSystem := reduced m.toSystem tauPrio
  initSafe := m.initSafe
  constraint := m.constraint
  actionConstraint := m.actionConstraint
  actionSafe := m.actionSafe

/-- Reflexive-transitive closure of a tau transition relation. -/
inductive TauStar {S : Type} (tau : S → S → Prop) : S → S → Prop
  | refl {s} : TauStar tau s s
  | step {s u v} : tau s u → TauStar tau u v → TauStar tau s v

theorem tauStar_trans {S : Type} {tau : S → S → Prop} {s u v : S}
    (h1 : TauStar tau s u) (h2 : TauStar tau u v) : TauStar tau s v := by
  induction h1 with
  | refl => exact h2
  | step hxy _ ih => exact .step hxy (ih h2)

theorem tauStar_mono {S : Type} {tau1 tau2 : S → S → Prop}
    (hsub : ∀ s u, tau1 s u → tau2 s u) {s v : S} (h : TauStar tau1 s v) :
    TauStar tau2 s v := by
  induction h with
  | refl => exact .refl
  | step hxy _ ih => exact .step (hsub _ _ hxy) ih

/-- Well-founded tau-confluence / deterministic right-mover certificate over `System S`.
    `tauAll` is the union of certified confluent / right-moving internal actions;
    `tauPrio` is a deterministic prioritized selector within `tauAll`. -/
structure ConfluenceCert {S : Type}
    (m : System S) (tauAll tauPrio : S → S → Prop) (measure : S → Nat) : Prop where
  tauPrio_sub : ∀ s u, tauPrio s u → tauAll s u
  tau_sub : ∀ s u, tauAll s u → m.next s u
  tau_det : ∀ s u₁ u₂, tauPrio s u₁ → tauPrio s u₂ → u₁ = u₂
  tau_wf : ∀ s u, tauAll s u → measure u < measure s
  diamond : ∀ s u t, tauAll s u → m.next s t → (t = u) ∨ (∃ w, m.next u w ∧ tauAll t w)
  tau_safe_bwd : ∀ s u, tauAll s u → m.safe u → m.safe s

theorem tauStar_exists_nf {S : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {measure : S → Nat} (c : ConfluenceCert m tauAll tauPrio measure) (s : S) :
    ∃ s', TauStar tauPrio s s' ∧ ¬ ∃ u, tauPrio s' u := by
  suffices h : ∀ n s, measure s = n → ∃ s', TauStar tauPrio s s' ∧ ¬ ∃ u, tauPrio s' u from
    h (measure s) s rfl
  intro n
  refine Nat.strongRecOn n ?_
  intro k ih s hms
  by_cases hen : ∃ u, tauPrio s u
  · obtain ⟨u, hsu⟩ := hen
    have hlt : measure u < k := hms ▸ c.tau_wf s u (c.tauPrio_sub s u hsu)
    obtain ⟨s', hus', hnf⟩ := ih (measure u) hlt u rfl
    exact ⟨s', .step hsu hus', hnf⟩
  · exact ⟨s, .refl, hen⟩

theorem tauStar_reachable_red {S : Type} {m : System S} {tauPrio : S → S → Prop}
    {s s' : S}
    (hr : Reachable (reduced m tauPrio) s) (ht : TauStar tauPrio s s') :
    Reachable (reduced m tauPrio) s' := by
  induction ht with
  | refl => exact hr
  | @step x y _ hxy _ ih =>
    have hstep : (reduced m tauPrio).next x y := by
      dsimp only [reduced, nextRed]
      have hen : ∃ u, tauPrio x u := ⟨y, hxy⟩
      simp [hen, hxy]
    exact ih (.step hr hstep)

theorem tauStar_diamond {S : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {measure : S → Nat} (c : ConfluenceCert m tauAll tauPrio measure) {s s' : S}
    (ht : TauStar tauAll s s') :
    ∀ {t : S}, m.next s t → ∃ t', TauStar tauAll t t' ∧ (s' = t' ∨ m.next s' t') := by
  induction ht with
  | refl =>
    intro t hst
    exact ⟨t, .refl, Or.inr hst⟩
  | @step x u y hxu huy ih =>
    intro t hxt
    rcases c.diamond x u t hxu hxt with rfl | ⟨w, huw, htw⟩
    · exact ⟨y, huy, Or.inl rfl⟩
    · obtain ⟨t', hwt', hrel⟩ := ih huw
      exact ⟨t', .step htw hwt', hrel⟩

theorem reachable_red_sub {S : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {measure : S → Nat} (c : ConfluenceCert m tauAll tauPrio measure) {s : S}
    (hr : Reachable (reduced m tauPrio) s) : Reachable m s := by
  induction hr with
  | initial hi => exact .initial hi
  | @step x y _ hxy ih =>
    dsimp only [reduced, nextRed] at hxy
    split at hxy
    · exact .step ih (c.tau_sub x y (c.tauPrio_sub x y hxy))
    · exact .step ih hxy

theorem reachable_to_red {S : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {measure : S → Nat} (c : ConfluenceCert m tauAll tauPrio measure) {s : S}
    (hr : Reachable m s) :
    ∃ s', TauStar tauAll s s' ∧ Reachable (reduced m tauPrio) s' := by
  induction hr with
  | initial hi =>
    exact ⟨_, .refl, .initial hi⟩
  | @step x y _ hxy ih =>
    obtain ⟨s₁, hxs1, hr1⟩ := ih
    obtain ⟨s₂, hs12, hnf2⟩ := tauStar_exists_nf c s₁
    have hxs2 : TauStar tauAll x s₂ := tauStar_trans hxs1 (tauStar_mono c.tauPrio_sub hs12)
    have hr2 : Reachable (reduced m tauPrio) s₂ := tauStar_reachable_red hr1 hs12
    obtain ⟨t', hyt', hrel⟩ := tauStar_diamond c hxs2 hxy
    rcases hrel with rfl | hstep
    · exact ⟨s₂, hyt', hr2⟩
    · have hred : (reduced m tauPrio).next s₂ t' := by
        dsimp only [reduced, nextRed]
        simp [hnf2, hstep]
      exact ⟨t', hyt', .step hr2 hred⟩

theorem tauStar_safe_bwd {S : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {measure : S → Nat} (c : ConfluenceCert m tauAll tauPrio measure) {s s' : S}
    (ht : TauStar tauAll s s') (hs' : m.safe s') : m.safe s := by
  induction ht with
  | refl => exact hs'
  | step hxy _ ih => exact c.tau_safe_bwd _ _ hxy (ih hs')

theorem confluence_safety_iff {S : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {measure : S → Nat} (c : ConfluenceCert m tauAll tauPrio measure) :
    (∀ s, Reachable m s → m.safe s) ↔
    (∀ s, Reachable (reduced m tauPrio) s → (reduced m tauPrio).safe s) := by
  constructor
  · intro hm s hr
    exact hm s (reachable_red_sub c hr)
  · intro hr s hm
    obtain ⟨s', hss', hrs'⟩ := reachable_to_red c hm
    exact tauStar_safe_bwd c hss' (hr s' hrs')

theorem confluence_specification_iff {S : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {measure : S → Nat} (c : ConfluenceCert m tauAll tauPrio measure) :
    (∀ s, Reachable (withStuttering m) s → m.safe s) ↔
    (∀ s, Reachable (withStuttering (reduced m tauPrio)) s → (reduced m tauPrio).safe s) := by
  simpa only [stuttering_reachable_iff] using confluence_safety_iff c

theorem confluence_counterexample_lifts {S : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {measure : S → Nat} (c : ConfluenceCert m tauAll tauPrio measure) {s : S}
    (hr : Reachable (reduced m tauPrio) s) (bad : ¬ (reduced m tauPrio).safe s) :
    Reachable m s ∧ ¬ m.safe s :=
  ⟨reachable_red_sub c hr, bad⟩

theorem confluence_deadlock_iff {S : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {measure : S → Nat} (c : ConfluenceCert m tauAll tauPrio measure) :
    (∃ s, Reachable m s ∧ ¬ ∃ t, m.next s t) ↔
    (∃ s, Reachable (reduced m tauPrio) s ∧ ¬ ∃ t, (reduced m tauPrio).next s t) := by
  constructor
  · rintro ⟨s, hs, hno⟩
    obtain ⟨s', hss', hrs'⟩ := reachable_to_red c hs
    cases hss' with
    | refl =>
      refine ⟨s, hrs', fun ⟨t, ht⟩ => ?_⟩
      dsimp only [reduced, nextRed] at ht
      split at ht
      · exact hno ⟨t, c.tau_sub s t (c.tauPrio_sub s t ht)⟩
      · exact hno ⟨t, ht⟩
    | step hsu _ =>
      exact False.elim (hno ⟨_, c.tau_sub _ _ hsu⟩)
  · rintro ⟨s, hrs, hno⟩
    have hnotau : ¬ ∃ u, tauPrio s u := by
      rintro ⟨u, hsu⟩
      apply hno
      refine ⟨u, ?_⟩
      dsimp only [reduced, nextRed]
      have hen : ∃ v, tauPrio s v := ⟨u, hsu⟩
      simp [hen, hsu]
    refine ⟨s, reachable_red_sub c hrs, fun ⟨t, ht⟩ => ?_⟩
    apply hno
    refine ⟨t, ?_⟩
    dsimp only [reduced, nextRed]
    simp [hnotau, ht]

theorem const_subst_confluence_certificate {S V : Type} {k : Nat}
    (sys : (Fin k → V) → System S) (tauAll tauPrio : S → S → Prop) (measure : S → Nat)
    (constVals targetVals : Fin k → V)
    (hSubst : ∀ i : Fin k, constVals i = targetVals i)
    (cert : ConfluenceCert (sys targetVals) tauAll tauPrio measure) :
    ConfluenceCert (sys constVals) tauAll tauPrio measure := by
  have hEq : constVals = targetVals := funext hSubst
  rw [hEq]
  exact cert

/- ---------------------------------------------------------------------------
   Constrained well-founded tau-confluence / right-mover certificate over
   `ConstrainedSystem State` (`Rules.lean`). Preserves `tlx-runtime`'s exact
   boundary-check semantics: `safe t ∧ actionSafe s t` is checked on every
   successor `t` of an `AdmittedReachable` state `s`, even when `¬ constraint t`
   or `¬ actionConstraint s t`.
   --------------------------------------------------------------------------- -/

structure ConstrainedConfluenceCert {S : Type}
    (m : ConstrainedSystem S) (tauAll tauPrio : S → S → Prop) (measure : S → Nat) : Prop where
  base : ConfluenceCert m.toSystem tauAll tauPrio measure
  tau_constraint_iff : ∀ s u, tauAll s u → (m.constraint s ↔ m.constraint u)
  tau_actionConstraint : ∀ s u, tauAll s u → m.actionConstraint s u
  tau_actionSafe : ∀ s u, tauAll s u → m.actionSafe s u
  diamond_constrained : ∀ s u t, tauAll s u → m.next s t →
    (t = u) ∨
    (∃ w, m.next u w ∧ tauAll t w ∧
      (m.actionConstraint s t ↔ m.actionConstraint u w) ∧
      (m.actionSafe s t ↔ m.actionSafe u w))

theorem admitted_implies_constraint {S : Type} {m : ConstrainedSystem S} {s : S}
    (h : AdmittedReachable m s) : m.constraint s := by
  cases h with
  | initial _ hc => exact hc
  | step _ _ hc _ => exact hc

theorem admitted_safe_of_constrainedSafe {S : Type} {m : ConstrainedSystem S}
    (hsafe : ConstrainedSafe m) {s : S} (hr : AdmittedReachable m s) : m.safe s := by
  cases hr with
  | initial hi _ => exact (hsafe.1 _ hi).1
  | step hr' hn _ _ => exact (hsafe.2 _ _ hr' hn).1

theorem tauStar_constraint_iff {S : Type} {m : ConstrainedSystem S} {tauAll tauPrio : S → S → Prop}
    {measure : S → Nat} (c : ConstrainedConfluenceCert m tauAll tauPrio measure) {s s' : S}
    (ht : TauStar tauAll s s') : m.constraint s ↔ m.constraint s' := by
  induction ht with
  | refl => exact Iff.rfl
  | step hxy _ ih => exact (c.tau_constraint_iff _ _ hxy).trans ih

theorem nextRed_sub {S : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {measure : S → Nat} (c : ConfluenceCert m tauAll tauPrio measure) {x y : S}
    (h : nextRed m.next tauPrio x y) : m.next x y := by
  dsimp only [nextRed] at h
  split at h
  · exact c.tau_sub x y (c.tauPrio_sub x y h)
  · exact h

theorem admitted_reachable_red_sub {S : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (c : ConstrainedConfluenceCert m tauAll tauPrio measure) {s : S}
    (hr : AdmittedReachable (reducedConstrained m tauPrio) s) : AdmittedReachable m s := by
  induction hr with
  | initial hi hc => exact .initial hi hc
  | step _ hxy hc hac ih => exact .step ih (nextRed_sub c.base hxy) hc hac

theorem tauStar_admitted_reachable_red {S : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (c : ConstrainedConfluenceCert m tauAll tauPrio measure) {s s' : S}
    (hr : AdmittedReachable (reducedConstrained m tauPrio) s) (ht : TauStar tauPrio s s') :
    AdmittedReachable (reducedConstrained m tauPrio) s' := by
  induction ht with
  | refl => exact hr
  | @step x y _ hxy _ ih =>
    have hstep : (reducedConstrained m tauPrio).next x y := by
      dsimp only [reducedConstrained, reduced, nextRed]
      have hen : ∃ u, tauPrio x u := ⟨y, hxy⟩
      simp [hen, hxy]
    have hcx : m.constraint x := admitted_implies_constraint (m := reducedConstrained m tauPrio) hr
    have htau : tauAll x y := c.base.tauPrio_sub x y hxy
    have hcy : m.constraint y := (c.tau_constraint_iff x y htau).mp hcx
    have hacy : m.actionConstraint x y := c.tau_actionConstraint x y htau
    exact ih (.step hr hstep hcy hacy)

theorem tauStar_diamond_constrained {S : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (c : ConstrainedConfluenceCert m tauAll tauPrio measure) {s s' : S}
    (ht : TauStar tauAll s s') :
    ∀ {t : S}, m.next s t →
      ∃ t', TauStar tauAll t t' ∧
        ((s' = t' ∧ m.actionConstraint s t ∧ m.actionSafe s t) ∨
         (m.next s' t' ∧
           (m.actionConstraint s t ↔ m.actionConstraint s' t') ∧
           (m.actionSafe s t ↔ m.actionSafe s' t'))) := by
  induction ht with
  | refl =>
    intro t hst
    exact ⟨t, .refl, Or.inr ⟨hst, Iff.rfl, Iff.rfl⟩⟩
  | @step x u y hxu huy ih =>
    intro t hxt
    rcases c.diamond_constrained x u t hxu hxt with rfl | ⟨w, huw, htw, hac, has⟩
    · exact ⟨y, huy, Or.inl ⟨rfl, c.tau_actionConstraint x t hxu, c.tau_actionSafe x t hxu⟩⟩
    · obtain ⟨t', hwt', hrel⟩ := ih huw
      rcases hrel with ⟨rfl, hacUW, hasUW⟩ | ⟨hnext, hacUW, hasUW⟩
      · exact ⟨y, .step htw hwt', Or.inl ⟨rfl, hac.mpr hacUW, has.mpr hasUW⟩⟩
      · exact ⟨t', .step htw hwt', Or.inr ⟨hnext, hac.trans hacUW, has.trans hasUW⟩⟩

theorem admitted_reachable_to_red {S : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (c : ConstrainedConfluenceCert m tauAll tauPrio measure) {s : S}
    (hr : AdmittedReachable m s) :
    ∃ s', TauStar tauAll s s' ∧ AdmittedReachable (reducedConstrained m tauPrio) s' := by
  induction hr with
  | initial hi hc =>
    exact ⟨_, .refl, .initial hi hc⟩
  | @step x y _ hxy hcy hacxy ih =>
    obtain ⟨s₁, hxs1, hr1⟩ := ih
    obtain ⟨s₂, hs12, hnf2⟩ := tauStar_exists_nf c.base s₁
    have hxs2 : TauStar tauAll x s₂ := tauStar_trans hxs1 (tauStar_mono c.base.tauPrio_sub hs12)
    have hr2 : AdmittedReachable (reducedConstrained m tauPrio) s₂ := tauStar_admitted_reachable_red c hr1 hs12
    obtain ⟨t', hyt', hrel⟩ := tauStar_diamond_constrained c hxs2 hxy
    rcases hrel with ⟨rfl, _, _⟩ | ⟨hstep, hacIff, _⟩
    · exact ⟨s₂, hyt', hr2⟩
    · have hred : (reducedConstrained m tauPrio).next s₂ t' := by
        dsimp only [reducedConstrained, reduced, nextRed]
        simp [hnf2, hstep]
      have hct' : m.constraint t' := (tauStar_constraint_iff c hyt').mp hcy
      have hact' : m.actionConstraint s₂ t' := hacIff.mp hacxy
      exact ⟨t', hyt', .step hr2 hred hct' hact'⟩

theorem constrained_confluence_safety_iff {S : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (c : ConstrainedConfluenceCert m tauAll tauPrio measure) :
    ConstrainedSafe m ↔ ConstrainedSafe (reducedConstrained m tauPrio) := by
  constructor
  · rintro ⟨hmInit, hmStep⟩
    refine ⟨hmInit, fun s t hr hred => hmStep s t (admitted_reachable_red_sub c hr) (nextRed_sub c.base hred)⟩
  · rintro ⟨hrInit, hrStep⟩
    refine ⟨hrInit, fun s t hs hst => ?_⟩
    obtain ⟨s₁, hss1, hr1⟩ := admitted_reachable_to_red c hs
    obtain ⟨s₂, hs12, hnf2⟩ := tauStar_exists_nf c.base s₁
    have hss2 : TauStar tauAll s s₂ := tauStar_trans hss1 (tauStar_mono c.base.tauPrio_sub hs12)
    have hr2 : AdmittedReachable (reducedConstrained m tauPrio) s₂ := tauStar_admitted_reachable_red c hr1 hs12
    obtain ⟨t', htt', hrel⟩ := tauStar_diamond_constrained c hss2 hst
    rcases hrel with ⟨rfl, _, has⟩ | ⟨hstep, _, hasIff⟩
    · have hsafe2 : m.safe s₂ := admitted_safe_of_constrainedSafe ⟨hrInit, hrStep⟩ hr2
      exact ⟨tauStar_safe_bwd c.base htt' hsafe2, has⟩
    · have hred : (reducedConstrained m tauPrio).next s₂ t' := by
        dsimp only [reducedConstrained, reduced, nextRed]
        simp [hnf2, hstep]
      have ⟨hsafe', has'⟩ := hrStep s₂ t' hr2 hred
      exact ⟨tauStar_safe_bwd c.base htt' hsafe', hasIff.mpr has'⟩

theorem constrained_confluence_init_counterexample_lifts {S : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (_c : ConstrainedConfluenceCert m tauAll tauPrio measure) {s : S}
    (hs : (reducedConstrained m tauPrio).initial s)
    (bad : ¬ ((reducedConstrained m tauPrio).safe s ∧ (reducedConstrained m tauPrio).initSafe s)) :
    m.initial s ∧ ¬ (m.safe s ∧ m.initSafe s) :=
  ⟨hs, bad⟩

theorem constrained_confluence_step_counterexample_lifts {S : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (c : ConstrainedConfluenceCert m tauAll tauPrio measure) {s t : S}
    (hs : AdmittedReachable (reducedConstrained m tauPrio) s)
    (hst : (reducedConstrained m tauPrio).next s t)
    (bad : ¬ ((reducedConstrained m tauPrio).safe t ∧ (reducedConstrained m tauPrio).actionSafe s t)) :
    AdmittedReachable m s ∧ m.next s t ∧ ¬ (m.safe t ∧ m.actionSafe s t) :=
  ⟨admitted_reachable_red_sub c hs, nextRed_sub c.base hst, bad⟩

theorem constrained_confluence_deadlock_iff {S : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (c : ConstrainedConfluenceCert m tauAll tauPrio measure) :
    (∃ s, AdmittedReachable m s ∧ ¬ ∃ t, m.next s t) ↔
    (∃ s, AdmittedReachable (reducedConstrained m tauPrio) s ∧
      ¬ ∃ t, (reducedConstrained m tauPrio).next s t) := by
  constructor
  · rintro ⟨s, hs, hno⟩
    obtain ⟨s', hss', hrs'⟩ := admitted_reachable_to_red c hs
    cases hss' with
    | refl =>
      exact ⟨s, hrs', fun ⟨t, ht⟩ => hno ⟨t, nextRed_sub c.base ht⟩⟩
    | step hsu _ =>
      exact False.elim (hno ⟨_, c.base.tau_sub _ _ hsu⟩)
  · rintro ⟨s, hrs, hno⟩
    have hnotau : ¬ ∃ u, tauPrio s u := by
      rintro ⟨u, hsu⟩
      apply hno
      refine ⟨u, ?_⟩
      dsimp only [reducedConstrained, reduced, nextRed]
      have hen : ∃ v, tauPrio s v := ⟨u, hsu⟩
      simp [hen, hsu]
    refine ⟨s, admitted_reachable_red_sub c hrs, fun ⟨t, ht⟩ => ?_⟩
    apply hno
    refine ⟨t, ?_⟩
    dsimp only [reducedConstrained, reduced, nextRed]
    simp [hnotau, ht]

theorem const_subst_constrained_confluence_certificate {S V : Type} {k : Nat}
    (sys : (Fin k → V) → ConstrainedSystem S) (tauAll tauPrio : S → S → Prop) (measure : S → Nat)
    (constVals targetVals : Fin k → V)
    (hSubst : ∀ i : Fin k, constVals i = targetVals i)
    (cert : ConstrainedConfluenceCert (sys targetVals) tauAll tauPrio measure) :
    ConstrainedConfluenceCert (sys constVals) tauAll tauPrio measure := by
  have hEq : constVals = targetVals := funext hSubst
  rw [hEq]
  exact cert

/- ---------------------------------------------------------------------------
   4-category slot-based disjunctive action model (`SlotModel`).
   Connects flattened multi-dimensional Phase, Data, Nat, and Set leaf slots
   to `ConfluenceCert` and `ConstrainedConfluenceCert` using kernel-checked
   (`decide`) read/write, `SetUnion`/right-mover, mutual-exclusion, measure,
   and observation/constraint preservation tables.
   --------------------------------------------------------------------------- -/

abbrev State (V SV : Type) (PCount PhaseCount DCount NCount SCount : Nat) :=
  (Fin PCount → Fin PhaseCount) × (Fin DCount → V) × (Fin NCount → Nat) × (Fin SCount → SV)

abbrev ViewTuple (V SV : Type) (PCount DCount NCount SCount : Nat) :=
  (Fin PCount → Nat) × (Fin DCount → V) × (Fin NCount → Nat) × (Fin SCount → SV)

inductive PhaseExpr (PhaseCount : Nat) where
  | const (ph : Fin PhaseCount)
  | ite (condId : Nat) (yes no : PhaseExpr PhaseCount)
  deriving DecidableEq

def PhaseExpr.eval {PhaseCount : Nat} (cond : Nat → Prop) : PhaseExpr PhaseCount → Fin PhaseCount
  | .const ph => ph
  | .ite cid yes no =>
    @_root_.ite (Fin PhaseCount) (cond cid) (Classical.propDecidable _) (yes.eval cond) (no.eval cond)

def PhaseExpr.allTargets {PhaseCount : Nat} (P : Fin PhaseCount → Bool) : PhaseExpr PhaseCount → Bool
  | .const ph => P ph
  | .ite _ yes no => yes.allTargets P && no.allTargets P

def PhaseExpr.allCondIds {PhaseCount : Nat} (P : Nat → Bool) : PhaseExpr PhaseCount → Bool
  | .const _ => true
  | .ite cid yes no => P cid && yes.allCondIds P && no.allCondIds P

theorem PhaseExpr.eval_satisfies {PhaseCount : Nat} (cond : Nat → Prop)
    (P : Fin PhaseCount → Bool) (e : PhaseExpr PhaseCount)
    (h : e.allTargets P = true) : P (e.eval cond) = true := by
  induction e with
  | const ph => exact h
  | ite cid yes no ihy ihn =>
    simp only [PhaseExpr.allTargets, Bool.and_eq_true] at h
    simp only [PhaseExpr.eval]
    split
    · exact ihy h.1
    · exact ihn h.2

theorem PhaseExpr.eval_congr {PhaseCount : Nat} (c1 c2 : Nat → Prop)
    (e : PhaseExpr PhaseCount) (P : Nat → Bool)
    (hAll : e.allCondIds P = true)
    (hEq : ∀ cid, P cid = true → (c1 cid ↔ c2 cid)) :
    e.eval c1 = e.eval c2 := by
  induction e with
  | const _ => rfl
  | ite cid yes no ihy ihn =>
    simp only [PhaseExpr.allCondIds, Bool.and_eq_true] at hAll
    simp only [PhaseExpr.eval]
    rw [propext (hEq cid hAll.1.1)]
    split
    · exact ihy hAll.1.2
    · exact ihn hAll.2

inductive NatMeasureKind where
  | none
  | direct
  | toBound (bound : Nat)
  deriving DecidableEq

def NatMeasureKind.eval : NatMeasureKind → Nat → Nat
  | .none, _ => 0
  | .direct, n => n
  | .toBound b, n => b - n

inductive TauNatOp where
  | keep
  | dec (delta : Nat)
  | inc (delta : Nat)
  | other
  deriving DecidableEq

inductive SetOp where
  | keep
  | union
  | other
  deriving DecidableEq

/-- Upward-monotone positive guard algebra over set slots. Because every
    constructor is positive in set membership, `eval_mono` is proved once by
    structural induction with zero external premises. -/
inductive MonoGuard (E : Type) (SCount : Nat) where
  | truth
  | mem (l : Fin SCount) (x : E)
  | nonempty (l : Fin SCount) (pred : E → Prop)
  | allOf (dom : E → Prop) (l : Fin SCount)
  | cardGe (l : Fin SCount) (pred : E → Prop) (k : Nat)
  | conj (a b : MonoGuard E SCount)
  | disj (a b : MonoGuard E SCount)

def MonoGuard.eval {E SV : Type} {SCount : Nat} (setMem : E → SV → Prop)
    (s : Fin SCount → SV) : MonoGuard E SCount → Prop
  | .truth => True
  | .mem l x => setMem x (s l)
  | .nonempty l pred => ∃ x, setMem x (s l) ∧ pred x
  | .allOf dom l => ∀ x, dom x → setMem x (s l)
  | .cardGe l pred k => ∃ xs : List E, xs.Nodup ∧ k ≤ xs.length ∧ ∀ x ∈ xs, setMem x (s l) ∧ pred x
  | .conj a b => a.eval setMem s ∧ b.eval setMem s
  | .disj a b => a.eval setMem s ∨ b.eval setMem s

theorem MonoGuard.eval_mono {E SV : Type} {SCount : Nat}
    {setMem : E → SV → Prop} {s₁ s₂ : Fin SCount → SV}
    (hsub : ∀ l x, setMem x (s₁ l) → setMem x (s₂ l))
    (g : MonoGuard E SCount) (h : g.eval setMem s₁) : g.eval setMem s₂ := by
  induction g with
  | truth => exact trivial
  | mem l x => exact hsub l x h
  | nonempty l pred =>
    obtain ⟨x, hm, hp⟩ := h
    exact ⟨x, hsub l x hm, hp⟩
  | allOf dom l =>
    intro x hdom
    exact hsub l x (h x hdom)
  | cardGe l pred k =>
    obtain ⟨xs, hnd, hlen, hall⟩ := h
    exact ⟨xs, hnd, hlen, fun x hx => ⟨hsub l x (hall x hx).1, (hall x hx).2⟩⟩
  | conj _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | disj _ _ iha ihb => exact h.elim (fun ha => Or.inl (iha ha)) (fun hb => Or.inr (ihb hb))

def foldlAdd {α : Type} (f : α → Nat) (xs : List α) : Nat :=
  xs.foldl (fun acc x => acc + f x) 0

theorem foldlAdd_shift {α : Type} (f : α → Nat) (xs : List α) (base : Nat) :
    xs.foldl (fun acc x => acc + f x) base = base + foldlAdd f xs := by
  induction xs generalizing base with
  | nil => simp [foldlAdd]
  | cons x xs ih =>
    simp only [foldlAdd, List.foldl_cons, Nat.zero_add]
    rw [ih (base + f x), ih (f x)]
    omega

theorem foldlAdd_le {α : Type} (f g : α → Nat) (xs : List α)
    (hle : ∀ x ∈ xs, f x ≤ g x) : foldlAdd f xs ≤ foldlAdd g xs := by
  induction xs with
  | nil => simp [foldlAdd]
  | cons x xs ih =>
    simp only [foldlAdd, List.foldl_cons, Nat.zero_add]
    rw [foldlAdd_shift f xs (f x), foldlAdd_shift g xs (g x)]
    have hx : f x ≤ g x := hle x (List.mem_cons_self ..)
    have hxs : foldlAdd f xs ≤ foldlAdd g xs := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy))
    omega

theorem foldlAdd_lt {α : Type} (f g : α → Nat) (xs : List α)
    (hle : ∀ x ∈ xs, f x ≤ g x) (hlt : ∃ x ∈ xs, f x < g x) :
    foldlAdd f xs < foldlAdd g xs := by
  induction xs with
  | nil =>
    obtain ⟨_, hmem, _⟩ := hlt
    cases hmem
  | cons x xs ih =>
    simp only [foldlAdd, List.foldl_cons, Nat.zero_add]
    rw [foldlAdd_shift f xs (f x), foldlAdd_shift g xs (g x)]
    have hxs_le : foldlAdd f xs ≤ foldlAdd g xs :=
      foldlAdd_le f g xs (fun y hy => hle y (List.mem_cons_of_mem _ hy))
    obtain ⟨w, hw_mem, hw_lt⟩ := hlt
    rcases List.mem_cons.mp hw_mem with rfl | hw_tail
    · omega
    · have hx : f x ≤ g x := hle x (List.mem_cons_self ..)
      have hxs_lt : foldlAdd f xs < foldlAdd g xs :=
        ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)) ⟨w, hw_tail, hw_lt⟩
      omega

def finAll (n : Nat) (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

def finAny (n : Nat) (p : Fin n → Bool) : Bool :=
  (List.finRange n).any p

theorem finAll_eq_true {n : Nat} {p : Fin n → Bool} (h : finAll n p = true) (i : Fin n) :
    p i = true :=
  (List.all_eq_true.mp h) i (List.mem_finRange i)

theorem finAny_eq_true {n : Nat} {p : Fin n → Bool} (h : finAny n p = true) :
    ∃ i : Fin n, p i = true := by
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
  exact ⟨i, hi⟩

def maskNat {NCount : Nat} (mask : Fin NCount → Bool) (n : Fin NCount → Nat) : Fin NCount → Nat :=
  fun k => if mask k then n k else 0

/-- Shared decidable check that every tau action preserves a projected view
    `(vPhaseClass, vData, vNat, vSet)` across every enabled state (including
    un-admitted boundary states). -/
def viewPreserved {PCount PhaseCount DCount NCount SCount ActCount TauCount : Nat}
    (tauLe : TauCount ≤ ActCount) (defaultPhase : Fin PhaseCount)
    (writesPhase : Fin ActCount → Fin PCount → Bool)
    (writesData : Fin ActCount → Fin DCount → Bool)
    (writesNat : Fin ActCount → Fin NCount → Bool)
    (setOp : Fin ActCount → Fin SCount → SetOp)
    (guardPhase : Fin ActCount → Fin PCount → Option (Fin PhaseCount))
    (tauPhaseExpr : Fin TauCount → Fin PCount → PhaseExpr PhaseCount)
    (vPhaseClass : Fin PCount → Fin PhaseCount → Nat)
    (vData : Fin DCount → Bool) (vNat : Fin NCount → Bool) (vSet : Fin SCount → Bool) : Bool :=
  finAll TauCount (fun t =>
    let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt tauLe⟩
    let phaseOk :=
      finAll PCount (fun i =>
        if writesPhase ta i then
          finAll PhaseCount (fun p => decide (vPhaseClass i p = vPhaseClass i defaultPhase)) ||
          match guardPhase ta i with
          | some src => (tauPhaseExpr t i).allTargets (fun dst => decide (vPhaseClass i dst = vPhaseClass i src))
          | none => false
        else true)
    let dataOk := finAll DCount (fun j => !(writesData ta j && vData j))
    let natOk := finAll NCount (fun k => !(writesNat ta k && vNat k))
    let setOk := finAll SCount (fun l => !((setOp ta l != .keep) && vSet l))
    phaseOk && dataOk && natOk && setOk)

structure SlotSpec (PCount PhaseCount DCount NCount SCount ActCount TauCount : Nat) where
  tauLe : TauCount ≤ ActCount
  defaultPhase : Fin PhaseCount
  -- Per-action slot read/write masks (actions `0 .. TauCount-1` are prioritized tau actions).
  readsPhase : Fin ActCount → Fin PCount → Bool
  writesPhase : Fin ActCount → Fin PCount → Bool
  readsData : Fin ActCount → Fin DCount → Bool
  writesData : Fin ActCount → Fin DCount → Bool
  readsNat : Fin ActCount → Fin NCount → Bool
  writesNat : Fin ActCount → Fin NCount → Bool
  readsSet : Fin ActCount → Fin SCount → Bool
  monoReadsSet : Fin ActCount → Fin SCount → Bool
  setOp : Fin ActCount → Fin SCount → SetOp
  -- Leading phase and nat guards for mutual exclusion and measure proofs.
  guardPhase : Fin ActCount → Fin PCount → Option (Fin PhaseCount)
  guardPhaseAllow : Fin ActCount → Fin PCount → Fin PhaseCount → Bool
  guardNatLo : Fin ActCount → Fin NCount → Nat
  guardNatHi : Fin ActCount → Fin NCount → Option Nat
  -- Phase ranks and nat measure kinds for well-foundedness.
  phaseRank : Fin PCount → Fin PhaseCount → Nat
  natMeasureKind : Fin NCount → NatMeasureKind
  -- Tau phase/nat update descriptors.
  tauPhaseExpr : Fin TauCount → Fin PCount → PhaseExpr PhaseCount
  tauNatOp : Fin TauCount → Fin NCount → TauNatOp
  -- Observation masks/classes for invariants, state constraints, action constraints, and action properties.
  obsPhaseClass : Fin PCount → Fin PhaseCount → Nat
  obsData : Fin DCount → Bool
  obsNat : Fin NCount → Bool
  obsSet : Fin SCount → Bool
  antiMonoObsSet : Fin SCount → Bool
  consPhaseClass : Fin PCount → Fin PhaseCount → Nat
  consData : Fin DCount → Bool
  consNat : Fin NCount → Bool
  consSet : Fin SCount → Bool
  actConsPhaseClass : Fin PCount → Fin PhaseCount → Nat
  actConsData : Fin DCount → Bool
  actConsNat : Fin NCount → Bool
  actConsSet : Fin SCount → Bool
  actSafePhaseClass : Fin PCount → Fin PhaseCount → Nat
  actSafeData : Fin DCount → Bool
  actSafeNat : Fin NCount → Bool
  actSafeSet : Fin SCount → Bool
  -- Kernel-checked structural obligations (discharged by `decide` on each lowered instance).
  guardReadsOk :
    finAll ActCount (fun a =>
      finAll PCount (fun i =>
        (match guardPhase a i with
         | none => true
         | some _ => readsPhase a i) &&
        (finAll PhaseCount (fun ph => guardPhaseAllow a i ph) || readsPhase a i)) &&
      finAll NCount (fun k =>
        (decide (guardNatLo a k = 0) && (guardNatHi a k).isNone) || readsNat a k)) = true
  tauNatConsistent :
    finAll TauCount (fun t =>
      finAll NCount (fun k =>
        let a : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt tauLe⟩
        match tauNatOp t k with
        | .keep => !writesNat a k
        | .dec _ => writesNat a k && readsNat a k
        | .inc _ => writesNat a k && readsNat a k
        | .other => writesNat a k)) = true
  allCommute :
    finAll TauCount (fun t =>
      let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt tauLe⟩
      finAll ActCount (fun a =>
        decide (ta.val = a.val) ||
        finAny PCount (fun i =>
          (match guardPhase ta i, guardPhase a i with
           | some p1, some p2 => decide (p1 ≠ p2)
           | _, _ => false) ||
          finAll PhaseCount (fun ph => !(guardPhaseAllow ta i ph && guardPhaseAllow a i ph))) ||
        finAny NCount (fun k =>
          (match guardNatHi ta k with
           | some hi => decide (hi < guardNatLo a k)
           | none => false) ||
          (match guardNatHi a k with
           | some hi => decide (hi < guardNatLo ta k)
           | none => false)) ||
        (finAll PCount (fun i =>
            !(writesPhase ta i && readsPhase a i) &&
            !(writesPhase ta i && writesPhase a i) &&
            !(writesPhase a i && readsPhase ta i)) &&
         finAll DCount (fun j =>
            !(writesData ta j && readsData a j) &&
            !(writesData ta j && writesData a j) &&
            !(writesData a j && readsData ta j)) &&
         finAll NCount (fun k =>
            !(writesNat ta k && readsNat a k) &&
            !(writesNat ta k && writesNat a k) &&
            !(writesNat a k && readsNat ta k)) &&
         finAll SCount (fun l =>
            match setOp ta l, setOp a l with
            | .keep, .keep => true
            | .union, .keep => !readsSet a l
            | .keep, .union => !readsSet ta l
            | .union, .union => !readsSet a l && !readsSet ta l
            | .other, .keep => !readsSet a l && !monoReadsSet a l
            | .keep, .other => !readsSet ta l && !monoReadsSet ta l
            | _, _ => false)))) = true
  allMeasureDecrease :
    finAll TauCount (fun t =>
      let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt tauLe⟩
      let phaseNonInc :=
        finAll PCount (fun i =>
          if writesPhase ta i then
            finAll PhaseCount (fun p => decide (phaseRank i p = 0)) ||
            match guardPhase ta i with
            | some src => (tauPhaseExpr t i).allTargets (fun dst => decide (phaseRank i dst ≤ phaseRank i src))
            | none => false
          else true)
      let natNonInc :=
        finAll NCount (fun k =>
          if writesNat ta k then
            match natMeasureKind k, tauNatOp t k with
            | .none, _ => true
            | .direct, .dec _ => true
            | .toBound _, .inc _ => true
            | _, _ => false
          else true)
      let phaseStrict :=
        finAny PCount (fun i =>
          if writesPhase ta i then
            match guardPhase ta i with
            | some src => (tauPhaseExpr t i).allTargets (fun dst => decide (phaseRank i dst < phaseRank i src))
            | none => false
          else false)
      let natStrict :=
        finAny NCount (fun k =>
          if writesNat ta k then
            match natMeasureKind k, tauNatOp t k with
            | .direct, .dec d => decide (d > 0)
            | .toBound _, .inc d => decide (d > 0)
            | _, _ => false
          else false)
      phaseNonInc && natNonInc && (phaseStrict || natStrict)) = true
  allObsPreserved :
    (viewPreserved tauLe defaultPhase writesPhase writesData writesNat setOp guardPhase tauPhaseExpr
      obsPhaseClass obsData obsNat obsSet &&
    finAll TauCount (fun t =>
      let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt tauLe⟩
      finAll SCount (fun l => !(antiMonoObsSet l && (setOp ta l == .other))))) = true
  allConsPreserved :
    viewPreserved tauLe defaultPhase writesPhase writesData writesNat setOp guardPhase tauPhaseExpr
      consPhaseClass consData consNat consSet = true
  allActConsPreserved :
    viewPreserved tauLe defaultPhase writesPhase writesData writesNat setOp guardPhase tauPhaseExpr
      actConsPhaseClass actConsData actConsNat actConsSet = true
  allActSafePreserved :
    viewPreserved tauLe defaultPhase writesPhase writesData writesNat setOp guardPhase tauPhaseExpr
      actSafePhaseClass actSafeData actSafeNat actSafeSet = true

structure SlotModel (V SV E W : Type) (PCount PhaseCount DCount NCount SCount ActCount TauCount : Nat)
    extends SlotSpec PCount PhaseCount DCount NCount SCount ActCount TauCount where
  defaultVal : V
  defaultSet : SV
  setCup : SV → SV → SV
  setMem : E → SV → Prop
  setCup_comm : ∀ a b, setCup a b = setCup b a
  setCup_assoc : ∀ a b c, setCup (setCup a b) c = setCup a (setCup b c)
  setMem_cup_left : ∀ x a b, setMem x a → setMem x (setCup a b)
  -- Semantic leaves (total over masked read views).
  initial : State V SV PCount PhaseCount DCount NCount SCount → Prop
  tauGuard : Fin TauCount → State V SV PCount PhaseCount DCount NCount SCount → Prop
  tauMonoGuard : Fin TauCount → State V SV PCount PhaseCount DCount NCount SCount → MonoGuard E SCount
  tauCond : Fin TauCount → Nat → State V SV PCount PhaseCount DCount NCount SCount → Prop
  tauData : Fin TauCount → State V SV PCount PhaseCount DCount NCount SCount → Fin DCount → V
  tauNatOther : Fin TauCount → State V SV PCount PhaseCount DCount NCount SCount → Fin NCount → Nat
  tauSetAdd : Fin TauCount → State V SV PCount PhaseCount DCount NCount SCount → Fin SCount → SV
  tauSetOther : Fin TauCount → State V SV PCount PhaseCount DCount NCount SCount → Fin SCount → SV
  actGuard : Fin ActCount → W → State V SV PCount PhaseCount DCount NCount SCount → Prop
  actMonoGuard : Fin ActCount → W → State V SV PCount PhaseCount DCount NCount SCount → MonoGuard E SCount
  actPhase : Fin ActCount → W → State V SV PCount PhaseCount DCount NCount SCount → Fin PCount → Fin PhaseCount
  actData : Fin ActCount → W → State V SV PCount PhaseCount DCount NCount SCount → Fin DCount → V
  actNat : Fin ActCount → W → State V SV PCount PhaseCount DCount NCount SCount → Fin NCount → Nat
  actSetAdd : Fin ActCount → W → State V SV PCount PhaseCount DCount NCount SCount → Fin SCount → SV
  actSetOther : Fin ActCount → W → State V SV PCount PhaseCount DCount NCount SCount → Fin SCount → SV
  observe : ViewTuple V SV PCount DCount NCount SCount → Prop
  observeSetElem : Fin SCount → ViewTuple V SV PCount DCount NCount SCount → E → Prop
  initSafe : State V SV PCount PhaseCount DCount NCount SCount → Prop
  constraintPred : ViewTuple V SV PCount DCount NCount SCount → Prop
  actionConstraintPred : ViewTuple V SV PCount DCount NCount SCount → ViewTuple V SV PCount DCount NCount SCount → Prop
  actionConstraint_refl : ∀ v, actionConstraintPred v v
  actionSafePred : ViewTuple V SV PCount DCount NCount SCount → ViewTuple V SV PCount DCount NCount SCount → Prop
  actionSafe_refl : ∀ v, actionSafePred v v

namespace SlotModel
variable {V SV E W : Type} {PCount PhaseCount DCount NCount SCount ActCount TauCount : Nat}
variable (m : SlotModel V SV E W PCount PhaseCount DCount NCount SCount ActCount TauCount)

def tauAct (t : Fin TauCount) : Fin ActCount :=
  ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩

def maskPhase (mask : Fin PCount → Bool) (p : Fin PCount → Fin PhaseCount) : Fin PCount → Fin PhaseCount :=
  fun i => if mask i then p i else m.defaultPhase

def maskData (mask : Fin DCount → Bool) (d : Fin DCount → V) : Fin DCount → V :=
  fun j => if mask j then d j else m.defaultVal

def maskSet (mask : Fin SCount → Bool) (s : Fin SCount → SV) : Fin SCount → SV :=
  fun l => if mask l then s l else m.defaultSet

def maskState (a : Fin ActCount) (s : State V SV PCount PhaseCount DCount NCount SCount) :
    State V SV PCount PhaseCount DCount NCount SCount :=
  (m.maskPhase (m.readsPhase a) s.1,
   m.maskData (m.readsData a) s.2.1,
   maskNat (m.readsNat a) s.2.2.1,
   m.maskSet (m.readsSet a) s.2.2.2)

def phaseGuardHolds (a : Fin ActCount) (p : Fin PCount → Fin PhaseCount) : Prop :=
  (∀ i ph, m.guardPhase a i = some ph → p i = ph) ∧
  (∀ i, m.guardPhaseAllow a i (p i) = true)

def natGuardHolds (a : Fin ActCount) (n : Fin NCount → Nat) : Prop :=
  ∀ k, m.guardNatLo a k ≤ n k ∧
    match m.guardNatHi a k with
    | none => True
    | some hi => n k ≤ hi

def tauNatGuard (t : Fin TauCount) (n : Fin NCount → Nat) : Prop :=
  ∀ k, match m.natMeasureKind k, m.tauNatOp t k with
    | .direct, .dec d => d ≤ n k
    | .toBound b, .inc d => n k + d ≤ b
    | _, _ => True

def tauEnabled (t : Fin TauCount) (s : State V SV PCount PhaseCount DCount NCount SCount) : Prop :=
  let ta := m.tauAct t
  let ms := m.maskState ta s
  m.phaseGuardHolds ta s.1 ∧
  m.natGuardHolds ta s.2.2.1 ∧
  m.tauNatGuard t s.2.2.1 ∧
  m.tauGuard t ms ∧
  (m.tauMonoGuard t ms).eval m.setMem (m.maskSet (m.monoReadsSet ta) s.2.2.2)

def tauApply (t : Fin TauCount) (s : State V SV PCount PhaseCount DCount NCount SCount) :
    State V SV PCount PhaseCount DCount NCount SCount :=
  let ta := m.tauAct t
  let ms := m.maskState ta s
  ( fun i => if m.writesPhase ta i then (m.tauPhaseExpr t i).eval (fun cid => m.tauCond t cid ms) else s.1 i,
    fun j => if m.writesData ta j then m.tauData t ms j else s.2.1 j,
    fun k => if m.writesNat ta k then
      match m.tauNatOp t k with
      | .keep => s.2.2.1 k
      | .dec d => ms.2.2.1 k - d
      | .inc d => ms.2.2.1 k + d
      | .other => m.tauNatOther t ms k
    else s.2.2.1 k,
    fun l => match m.setOp ta l with
      | .keep => s.2.2.2 l
      | .union => m.setCup (s.2.2.2 l) (m.tauSetAdd t ms l)
      | .other => m.tauSetOther t ms l )

def tauStep (t : Fin TauCount) (s u : State V SV PCount PhaseCount DCount NCount SCount) : Prop :=
  m.tauEnabled t s ∧ u = m.tauApply t s

def nonTauStep (a : Fin ActCount) (s u : State V SV PCount PhaseCount DCount NCount SCount) : Prop :=
  ∃ w : W,
    let ms := m.maskState a s
    m.phaseGuardHolds a s.1 ∧
    m.natGuardHolds a s.2.2.1 ∧
    m.actGuard a w ms ∧
    (m.actMonoGuard a w ms).eval m.setMem (m.maskSet (m.monoReadsSet a) s.2.2.2) ∧
    u = ( fun i => if m.writesPhase a i then m.actPhase a w ms i else s.1 i,
          fun j => if m.writesData a j then m.actData a w ms j else s.2.1 j,
          fun k => if m.writesNat a k then m.actNat a w ms k else s.2.2.1 k,
          fun l => match m.setOp a l with
            | .keep => s.2.2.2 l
            | .union => m.setCup (s.2.2.2 l) (m.actSetAdd a w ms l)
            | .other => m.actSetOther a w ms l )

def actionStep (a : Fin ActCount) (s u : State V SV PCount PhaseCount DCount NCount SCount) : Prop :=
  if h : a.val < TauCount then
    m.tauStep ⟨a.val, h⟩ s u
  else
    m.nonTauStep a s u

def tauAll (s u : State V SV PCount PhaseCount DCount NCount SCount) : Prop :=
  ∃ t : Fin TauCount, m.tauStep t s u

def tauPrio (s u : State V SV PCount PhaseCount DCount NCount SCount) : Prop :=
  ∃ t : Fin TauCount, m.tauStep t s u ∧ ∀ t' : Fin TauCount, t'.val < t.val → ¬ m.tauEnabled t' s

def measure (s : State V SV PCount PhaseCount DCount NCount SCount) : Nat :=
  foldlAdd (fun i => m.phaseRank i (s.1 i)) (List.finRange PCount) +
  foldlAdd (fun k => (m.natMeasureKind k).eval (s.2.2.1 k)) (List.finRange NCount)

def projectView
    (vPhaseClass : Fin PCount → Fin PhaseCount → Nat)
    (vData : Fin DCount → Bool) (vNat : Fin NCount → Bool) (vSet : Fin SCount → Bool)
    (s : State V SV PCount PhaseCount DCount NCount SCount) :
    ViewTuple V SV PCount DCount NCount SCount :=
  ( fun i => vPhaseClass i (s.1 i),
    fun j => if vData j then s.2.1 j else m.defaultVal,
    fun k => if vNat k then s.2.2.1 k else 0,
    fun l => if vSet l then s.2.2.2 l else m.defaultSet )

def obsView (s : State V SV PCount PhaseCount DCount NCount SCount) :
    ViewTuple V SV PCount DCount NCount SCount :=
  m.projectView m.obsPhaseClass m.obsData m.obsNat m.obsSet s

def consView (s : State V SV PCount PhaseCount DCount NCount SCount) :
    ViewTuple V SV PCount DCount NCount SCount :=
  m.projectView m.consPhaseClass m.consData m.consNat m.consSet s

def actConsView (s : State V SV PCount PhaseCount DCount NCount SCount) :
    ViewTuple V SV PCount DCount NCount SCount :=
  m.projectView m.actConsPhaseClass m.actConsData m.actConsNat m.actConsSet s

def actSafeView (s : State V SV PCount PhaseCount DCount NCount SCount) :
    ViewTuple V SV PCount DCount NCount SCount :=
  m.projectView m.actSafePhaseClass m.actSafeData m.actSafeNat m.actSafeSet s

def concrete : System (State V SV PCount PhaseCount DCount NCount SCount) where
  initial := m.initial
  next s t := ∃ a : Fin ActCount, m.actionStep a s t
  safe s :=
    let v := m.obsView s
    m.observe v ∧
    ∀ l : Fin SCount, m.antiMonoObsSet l = true → ∀ x : E, m.setMem x (s.2.2.2 l) → m.observeSetElem l v x

def constrainedConcrete : ConstrainedSystem (State V SV PCount PhaseCount DCount NCount SCount) where
  toSystem := m.concrete
  initSafe := m.initSafe
  constraint s := m.constraintPred (m.consView s)
  actionConstraint s t := m.actionConstraintPred (m.actConsView s) (m.actConsView t)
  actionSafe s t := m.actionSafePred (m.actSafeView s) (m.actSafeView t)

def reduced : System (State V SV PCount PhaseCount DCount NCount SCount) :=
  ConfluenceRule.reduced m.concrete m.tauPrio

def constrainedReduced : ConstrainedSystem (State V SV PCount PhaseCount DCount NCount SCount) :=
  ConfluenceRule.reducedConstrained m.constrainedConcrete m.tauPrio

private theorem tauStep_is_actionStep (t : Fin TauCount)
    (s u : State V SV PCount PhaseCount DCount NCount SCount) (h : m.tauStep t s u) :
    m.actionStep (m.tauAct t) s u := by
  unfold actionStep tauAct
  split
  · exact h
  · rename_i h'
    exact False.elim (h' t.isLt)

private theorem tauPrio_sub_aux (s u : State V SV PCount PhaseCount DCount NCount SCount)
    (h : m.tauPrio s u) : m.tauAll s u := by
  obtain ⟨t, ht, _⟩ := h
  exact ⟨t, ht⟩

private theorem tau_sub_aux (s u : State V SV PCount PhaseCount DCount NCount SCount)
    (h : m.tauAll s u) : m.concrete.next s u := by
  obtain ⟨t, ht⟩ := h
  exact ⟨m.tauAct t, m.tauStep_is_actionStep t s u ht⟩

private theorem tau_det_aux (s u₁ u₂ : State V SV PCount PhaseCount DCount NCount SCount)
    (h1 : m.tauPrio s u₁) (h2 : m.tauPrio s u₂) : u₁ = u₂ := by
  obtain ⟨t1, ⟨he1, rfl⟩, hmin1⟩ := h1
  obtain ⟨t2, ⟨he2, rfl⟩, hmin2⟩ := h2
  have heq : t1 = t2 := by
    apply Fin.ext
    rcases Nat.lt_trichotomy t1.val t2.val with hlt | heq | hgt
    · exact False.elim (hmin2 t1 hlt he1)
    · exact heq
    · exact False.elim (hmin1 t2 hgt he2)
  subst heq
  rfl

private theorem tau_wf_aux (s u : State V SV PCount PhaseCount DCount NCount SCount)
    (h : m.tauAll s u) : m.measure u < m.measure s := by
  obtain ⟨t, ⟨hpg, _, hng, _, _⟩, rfl⟩ := h
  have hall := finAll_eq_true m.allMeasureDecrease t
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hall
  obtain ⟨⟨hPhaseNonInc, hNatNonInc⟩, hStrict⟩ := hall
  have hPhaseLe : ∀ i ∈ List.finRange PCount,
      m.phaseRank i ((m.tauApply t s).1 i) ≤ m.phaseRank i (s.1 i) := by
    intro i _
    have hi := finAll_eq_true hPhaseNonInc i
    by_cases hw : m.writesPhase (m.tauAct t) i = true
    · have hw' : m.writesPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = true := hw
      simp only [hw', ite_true, Bool.or_eq_true] at hi
      simp only [tauApply, hw, ite_true]
      rcases hi with hzero | hguard
      · have hz1 : m.phaseRank i ((m.tauPhaseExpr t i).eval (fun cid => m.tauCond t cid (m.maskState (m.tauAct t) s))) = 0 :=
          decide_eq_true_eq.mp (finAll_eq_true hzero _)
        have hz2 : m.phaseRank i (s.1 i) = 0 := decide_eq_true_eq.mp (finAll_eq_true hzero (s.1 i))
        omega
      · cases hgp : m.guardPhase (m.tauAct t) i with
        | none =>
          have hgp' : m.guardPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = none := hgp
          simp [hgp'] at hguard
        | some src =>
          have hgp' : m.guardPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = some src := hgp
          simp only [hgp'] at hguard
          have hsrc : s.1 i = src := hpg.1 i src hgp
          rw [hsrc]
          exact decide_eq_true_eq.mp (PhaseExpr.eval_satisfies _ _ _ hguard)
    · have hwf : m.writesPhase (m.tauAct t) i = false := Bool.eq_false_iff.mpr hw
      simp [tauApply, hwf]
  have hNatLe : ∀ k ∈ List.finRange NCount,
      (m.natMeasureKind k).eval ((m.tauApply t s).2.2.1 k) ≤ (m.natMeasureKind k).eval (s.2.2.1 k) := by
    intro k _
    have hk := finAll_eq_true hNatNonInc k
    have hcons := finAll_eq_true (finAll_eq_true m.tauNatConsistent t) k
    by_cases hw : m.writesNat (m.tauAct t) k = true
    · have hw' : m.writesNat ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ k = true := hw
      simp only [hw', ite_true] at hk
      simp only [tauApply, hw, ite_true]
      cases hmk : m.natMeasureKind k with
      | none => simp [NatMeasureKind.eval]
      | direct =>
        cases hop : m.tauNatOp t k with
        | dec d =>
          simp only [hop, Bool.and_eq_true] at hcons
          have hrn : m.readsNat (m.tauAct t) k = true := hcons.2
          simp only [NatMeasureKind.eval, maskState, maskNat, hrn, ite_true]
          omega
        | keep | inc _ | other => simp [hmk, hop] at hk
      | toBound b =>
        cases hop : m.tauNatOp t k with
        | inc d =>
          simp only [hop, Bool.and_eq_true] at hcons
          have hrn : m.readsNat (m.tauAct t) k = true := hcons.2
          simp only [NatMeasureKind.eval, maskState, maskNat, hrn, ite_true]
          omega
        | keep | dec _ | other => simp [hmk, hop] at hk
    · have hwf : m.writesNat (m.tauAct t) k = false := Bool.eq_false_iff.mpr hw
      simp [tauApply, hwf]
  have hPLe := foldlAdd_le _ _ (List.finRange PCount) hPhaseLe
  have hNLe := foldlAdd_le _ _ (List.finRange NCount) hNatLe
  unfold measure
  rcases hStrict with hPStrict | hNStrict
  · obtain ⟨i, hi⟩ := finAny_eq_true hPStrict
    have hPLt : foldlAdd (fun i => m.phaseRank i ((m.tauApply t s).1 i)) (List.finRange PCount) <
        foldlAdd (fun i => m.phaseRank i (s.1 i)) (List.finRange PCount) := by
      refine foldlAdd_lt _ _ (List.finRange PCount) hPhaseLe ⟨i, List.mem_finRange i, ?_⟩
      by_cases hw : m.writesPhase (m.tauAct t) i = true
      · have hw' : m.writesPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = true := hw
        simp only [hw', ite_true] at hi
        cases hgp : m.guardPhase (m.tauAct t) i with
        | none =>
          have hgp' : m.guardPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = none := hgp
          simp [hgp'] at hi
        | some src =>
          have hgp' : m.guardPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = some src := hgp
          simp only [hgp'] at hi
          have hsrc : s.1 i = src := hpg.1 i src hgp
          simp only [tauApply, hw, ite_true, hsrc]
          exact decide_eq_true_eq.mp (PhaseExpr.eval_satisfies _ _ _ hi)
      · have hwf : m.writesPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = false :=
          Bool.eq_false_iff.mpr hw
        simp [hwf] at hi
    omega
  · obtain ⟨k, hk⟩ := finAny_eq_true hNStrict
    have hNLt : foldlAdd (fun k => (m.natMeasureKind k).eval ((m.tauApply t s).2.2.1 k)) (List.finRange NCount) <
        foldlAdd (fun k => (m.natMeasureKind k).eval (s.2.2.1 k)) (List.finRange NCount) := by
      refine foldlAdd_lt _ _ (List.finRange NCount) hNatLe ⟨k, List.mem_finRange k, ?_⟩
      have hcons := finAll_eq_true (finAll_eq_true m.tauNatConsistent t) k
      have hgk := hng k
      by_cases hw : m.writesNat (m.tauAct t) k = true
      · have hw' : m.writesNat ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ k = true := hw
        simp only [hw', ite_true] at hk
        cases hmk : m.natMeasureKind k with
        | none => simp [hmk] at hk
        | direct =>
          cases hop : m.tauNatOp t k with
          | dec d =>
            simp only [hmk, hop, decide_eq_true_eq] at hk hgk
            simp only [hop, Bool.and_eq_true] at hcons
            have hrn : m.readsNat (m.tauAct t) k = true := hcons.2
            simp only [tauApply, hw, ite_true, hop, NatMeasureKind.eval, maskState, maskNat, hrn]
            omega
          | keep | inc _ | other => simp [hmk, hop] at hk
        | toBound b =>
          cases hop : m.tauNatOp t k with
          | inc d =>
            simp only [hmk, hop, decide_eq_true_eq] at hk hgk
            simp only [hop, Bool.and_eq_true] at hcons
            have hrn : m.readsNat (m.tauAct t) k = true := hcons.2
            simp only [tauApply, hw, ite_true, hop, NatMeasureKind.eval, maskState, maskNat, hrn]
            omega
          | keep | dec _ | other => simp [hmk, hop] at hk
      · have hwf : m.writesNat ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ k = false :=
          Bool.eq_false_iff.mpr hw
        simp [hwf] at hk
    omega

private theorem view_preserved_aux
    (vPhaseClass : Fin PCount → Fin PhaseCount → Nat)
    (vData : Fin DCount → Bool) (vNat : Fin NCount → Bool) (vSet : Fin SCount → Bool)
    (hPres : viewPreserved m.tauLe m.defaultPhase m.writesPhase m.writesData m.writesNat
      m.setOp m.guardPhase m.tauPhaseExpr vPhaseClass vData vNat vSet = true)
    (t : Fin TauCount) (s : State V SV PCount PhaseCount DCount NCount SCount)
    (hpg : m.phaseGuardHolds (m.tauAct t) s.1) :
    m.projectView vPhaseClass vData vNat vSet (m.tauApply t s) =
      m.projectView vPhaseClass vData vNat vSet s := by
  have hall := finAll_eq_true hPres t
  simp only [Bool.and_eq_true] at hall
  obtain ⟨⟨⟨hPhaseOk, hDataOk⟩, hNatOk⟩, hSetOk⟩ := hall
  unfold projectView
  apply Prod.ext
  · funext i
    have hi := finAll_eq_true hPhaseOk i
    by_cases hw : m.writesPhase (m.tauAct t) i = true
    · have hw' : m.writesPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = true := hw
      simp only [hw', ite_true, Bool.or_eq_true] at hi
      simp only [tauApply, hw, ite_true]
      rcases hi with hconst | hguard
      · have h1 : vPhaseClass i ((m.tauPhaseExpr t i).eval (fun cid => m.tauCond t cid (m.maskState (m.tauAct t) s))) =
            vPhaseClass i m.defaultPhase :=
          decide_eq_true_eq.mp (finAll_eq_true hconst _)
        have h2 : vPhaseClass i (s.1 i) = vPhaseClass i m.defaultPhase :=
          decide_eq_true_eq.mp (finAll_eq_true hconst (s.1 i))
        exact h1.trans h2.symm
      · cases hgp : m.guardPhase (m.tauAct t) i with
        | none =>
          have hgp' : m.guardPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = none := hgp
          simp [hgp'] at hguard
        | some src =>
          have hgp' : m.guardPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = some src := hgp
          simp only [hgp'] at hguard
          have hsrc : s.1 i = src := hpg.1 i src hgp
          rw [hsrc]
          exact decide_eq_true_eq.mp (PhaseExpr.eval_satisfies _ _ _ hguard)
    · have hwf : m.writesPhase (m.tauAct t) i = false := Bool.eq_false_iff.mpr hw
      simp [tauApply, hwf]
  · apply Prod.ext
    · funext j
      have hj := finAll_eq_true hDataOk j
      by_cases ho : vData j = true
      · simp only [ho, Bool.and_true, Bool.not_eq_true'] at hj
        have hj' : m.writesData (m.tauAct t) j = false := hj
        simp [tauApply, ho, hj']
      · have hof : vData j = false := Bool.eq_false_iff.mpr ho
        simp [hof]
    · apply Prod.ext
      · funext k
        have hk := finAll_eq_true hNatOk k
        by_cases ho : vNat k = true
        · simp only [ho, Bool.and_true, Bool.not_eq_true'] at hk
          have hk' : m.writesNat (m.tauAct t) k = false := hk
          simp [tauApply, ho, hk']
        · have hof : vNat k = false := Bool.eq_false_iff.mpr ho
          simp [hof]
      · funext l
        have hl := finAll_eq_true hSetOk l
        by_cases ho : vSet l = true
        · simp only [ho, Bool.and_true, Bool.not_eq_true', bne_eq_false_iff_eq] at hl
          have hl' : m.setOp (m.tauAct t) l = .keep := hl
          simp [tauApply, ho, hl']
        · have hof : vSet l = false := Bool.eq_false_iff.mpr ho
          simp [hof]

private theorem tau_safe_bwd_aux (s u : State V SV PCount PhaseCount DCount NCount SCount)
    (h : m.tauAll s u) (hsu : m.concrete.safe u) : m.concrete.safe s := by
  obtain ⟨t, ⟨hpg, _, _, _, _⟩, rfl⟩ := h
  have hall := m.allObsPreserved
  simp only [Bool.and_eq_true] at hall
  have hobs : m.obsView (m.tauApply t s) = m.obsView s :=
    m.view_preserved_aux m.obsPhaseClass m.obsData m.obsNat m.obsSet hall.1 t s hpg
  refine ⟨?_, ?_⟩
  · have h1 := hsu.1
    rwa [hobs] at h1
  · intro l hl x hmem
    have hanti := finAll_eq_true (finAll_eq_true hall.2 t) l
    simp only [hl, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at hanti
    have hmemU : m.setMem x ((m.tauApply t s).2.2.2 l) := by
      simp only [tauApply]
      cases hop : m.setOp (m.tauAct t) l with
      | keep => exact hmem
      | union => exact m.setMem_cup_left x _ _ hmem
      | other => exact False.elim (hanti hop)
    have h2 := hsu.2 l hl x hmemU
    rwa [hobs] at h2

private theorem tau_constraint_iff_aux (s u : State V SV PCount PhaseCount DCount NCount SCount)
    (h : m.tauAll s u) : m.constrainedConcrete.constraint s ↔ m.constrainedConcrete.constraint u := by
  obtain ⟨t, ⟨hpg, _, _, _, _⟩, rfl⟩ := h
  have hcons : m.consView (m.tauApply t s) = m.consView s :=
    m.view_preserved_aux m.consPhaseClass m.consData m.consNat m.consSet m.allConsPreserved t s hpg
  change m.constraintPred (m.consView s) ↔ m.constraintPred (m.consView (m.tauApply t s))
  rw [hcons]

private theorem tau_actConsView_eq (s u : State V SV PCount PhaseCount DCount NCount SCount)
    (h : m.tauAll s u) : m.actConsView u = m.actConsView s := by
  obtain ⟨t, ⟨hpg, _, _, _, _⟩, rfl⟩ := h
  exact m.view_preserved_aux m.actConsPhaseClass m.actConsData m.actConsNat m.actConsSet m.allActConsPreserved t s hpg

private theorem tau_actSafeView_eq (s u : State V SV PCount PhaseCount DCount NCount SCount)
    (h : m.tauAll s u) : m.actSafeView u = m.actSafeView s := by
  obtain ⟨t, ⟨hpg, _, _, _, _⟩, rfl⟩ := h
  exact m.view_preserved_aux m.actSafePhaseClass m.actSafeData m.actSafeNat m.actSafeSet m.allActSafePreserved t s hpg

private theorem tau_actionConstraint_aux (s u : State V SV PCount PhaseCount DCount NCount SCount)
    (h : m.tauAll s u) : m.constrainedConcrete.actionConstraint s u := by
  change m.actionConstraintPred (m.actConsView s) (m.actConsView u)
  rw [m.tau_actConsView_eq s u h]
  exact m.actionConstraint_refl _

private theorem tau_actionSafe_aux (s u : State V SV PCount PhaseCount DCount NCount SCount)
    (h : m.tauAll s u) : m.constrainedConcrete.actionSafe s u := by
  change m.actionSafePred (m.actSafeView s) (m.actSafeView u)
  rw [m.tau_actSafeView_eq s u h]
  exact m.actionSafe_refl _

private theorem maskState_congr (a : Fin ActCount)
    (s v : State V SV PCount PhaseCount DCount NCount SCount)
    (hp : ∀ i, m.readsPhase a i = true → v.1 i = s.1 i)
    (hd : ∀ j, m.readsData a j = true → v.2.1 j = s.2.1 j)
    (hn : ∀ k, m.readsNat a k = true → v.2.2.1 k = s.2.2.1 k)
    (hs : ∀ l, m.readsSet a l = true → v.2.2.2 l = s.2.2.2 l) :
    m.maskState a v = m.maskState a s := by
  unfold maskState
  apply Prod.ext
  · funext i; unfold maskPhase; by_cases hr : m.readsPhase a i = true <;> simp [hr, hp]
  · apply Prod.ext
    · funext j; unfold maskData; by_cases hr : m.readsData a j = true <;> simp [hr, hd]
    · apply Prod.ext
      · funext k; unfold maskNat; by_cases hr : m.readsNat a k = true <;> simp [hr, hn]
      · funext l; unfold maskSet; by_cases hr : m.readsSet a l = true <;> simp [hr, hs]

private theorem guards_congr (a : Fin ActCount)
    (s v : State V SV PCount PhaseCount DCount NCount SCount)
    (hp : ∀ i, m.readsPhase a i = true → v.1 i = s.1 i)
    (hn : ∀ k, m.readsNat a k = true → v.2.2.1 k = s.2.2.1 k)
    (hpg : m.phaseGuardHolds a s.1) (hng : m.natGuardHolds a s.2.2.1) :
    m.phaseGuardHolds a v.1 ∧ m.natGuardHolds a v.2.2.1 := by
  have hgrok := finAll_eq_true m.guardReadsOk a
  simp only [Bool.and_eq_true] at hgrok
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i ph hgp
    have hi := finAll_eq_true hgrok.1 i
    simp only [Bool.and_eq_true] at hi
    have hr : m.readsPhase a i = true := by simpa [hgp] using hi.1
    rw [hp i hr]
    exact hpg.1 i ph hgp
  · intro i
    have hi := finAll_eq_true hgrok.1 i
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hi
    rcases hi.2 with hall | hr
    · exact finAll_eq_true hall (v.1 i)
    · rw [hp i hr]; exact hpg.2 i
  · intro k
    have hk := finAll_eq_true hgrok.2 k
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
    rcases hk with ⟨hlo, hhi⟩ | hr
    · have hnone : m.guardNatHi a k = none := Option.isNone_iff_eq_none.mp hhi
      simp [hlo, hnone]
    · rw [hn k hr]; exact hng k

private theorem tauEnabled_congr (t : Fin TauCount)
    (s v : State V SV PCount PhaseCount DCount NCount SCount)
    (hp : ∀ i, m.readsPhase (m.tauAct t) i = true → v.1 i = s.1 i)
    (hd : ∀ j, m.readsData (m.tauAct t) j = true → v.2.1 j = s.2.1 j)
    (hn : ∀ k, m.readsNat (m.tauAct t) k = true → v.2.2.1 k = s.2.2.1 k)
    (hs : ∀ l, m.readsSet (m.tauAct t) l = true → v.2.2.2 l = s.2.2.2 l)
    (hmono : ∀ l x, m.monoReadsSet (m.tauAct t) l = true → m.setMem x (s.2.2.2 l) → m.setMem x (v.2.2.2 l))
    (h : m.tauEnabled t s) : m.tauEnabled t v := by
  have hms := m.maskState_congr (m.tauAct t) s v hp hd hn hs
  have ⟨hpg', hng'⟩ := m.guards_congr (m.tauAct t) s v hp hn h.1 h.2.1
  refine ⟨hpg', hng', ?_, ?_, ?_⟩
  · intro k
    have hcons := finAll_eq_true (finAll_eq_true m.tauNatConsistent t) k
    have hgk := h.2.2.1 k
    cases hmk : m.natMeasureKind k <;> cases hop : m.tauNatOp t k
    all_goals try exact trivial
    · simp only [hop, Bool.and_eq_true] at hcons
      rw [hn k hcons.2]
      simpa [hmk, hop] using hgk
    · simp only [hop, Bool.and_eq_true] at hcons
      rw [hn k hcons.2]
      simpa [hmk, hop] using hgk
  · rw [hms]; exact h.2.2.2.1
  · rw [hms]
    refine MonoGuard.eval_mono (fun l x hmem => ?_) _ h.2.2.2.2
    unfold maskSet at hmem ⊢
    by_cases hmr : m.monoReadsSet (m.tauAct t) l = true
    · simp only [hmr, ite_true] at hmem ⊢
      exact hmono l x hmr hmem
    · simp only [hmr, Bool.false_eq_true, ite_false] at hmem ⊢
      exact hmem

private theorem diamond_aux (s u v : State V SV PCount PhaseCount DCount NCount SCount)
    (hsu : m.tauAll s u) (hsv : m.concrete.next s v) :
    (v = u) ∨ (∃ w, m.concrete.next u w ∧ m.tauAll v w) := by
  obtain ⟨t, htStep, hu_eq⟩ := hsu
  subst hu_eq
  obtain ⟨a, haStep⟩ := hsv
  have hcomm := finAll_eq_true (finAll_eq_true m.allCommute t) a
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcomm
  rcases hcomm with ((heq | hpmutex) | hnmutex) | hdisj
  · left
    unfold actionStep at haStep
    have hlt : a.val < TauCount := heq ▸ t.isLt
    split at haStep
    · have hfin : (⟨a.val, hlt⟩ : Fin TauCount) = t := Fin.ext heq.symm
      rw [hfin] at haStep
      exact haStep.2
    · rename_i h'
      exact False.elim (h' hlt)
  · exfalso
    obtain ⟨i, hi⟩ := finAny_eq_true hpmutex
    simp only [Bool.or_eq_true] at hi
    have haGuard : m.phaseGuardHolds a s.1 := by
      unfold actionStep at haStep
      split at haStep
      · exact haStep.1.1
      · obtain ⟨_, hg, _, _, _, _⟩ := haStep
        exact hg
    rcases hi with hpeq | hpallow
    · cases h1 : m.guardPhase (m.tauAct t) i with
      | none =>
        have h1' : m.guardPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = none := h1
        simp [h1'] at hpeq
      | some p1 =>
        have h1' : m.guardPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = some p1 := h1
        cases h2 : m.guardPhase a i with
        | none => simp [h1', h2] at hpeq
        | some p2 =>
          simp only [h1', h2, decide_eq_true_eq] at hpeq
          have hs1 : s.1 i = p1 := htStep.1.1 i p1 h1
          have hs2 : s.1 i = p2 := haGuard.1 i p2 h2
          exact hpeq (hs1.symm.trans hs2)
    · have hnot := finAll_eq_true hpallow (s.1 i)
      have h1 : m.guardPhaseAllow (m.tauAct t) i (s.1 i) = true := htStep.1.2 i
      have h2 : m.guardPhaseAllow a i (s.1 i) = true := haGuard.2 i
      have h1' : m.guardPhaseAllow ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i (s.1 i) = true := h1
      simp [h1', h2] at hnot
  · exfalso
    obtain ⟨k, hk⟩ := finAny_eq_true hnmutex
    simp only [Bool.or_eq_true] at hk
    have haNG : m.natGuardHolds a s.2.2.1 := by
      unfold actionStep at haStep
      split at haStep
      · exact haStep.1.2.1
      · obtain ⟨_, _, hng, _, _, _⟩ := haStep
        exact hng
    rcases hk with hta_hi | ha_hi
    · cases h1 : m.guardNatHi (m.tauAct t) k with
      | none =>
        have h1' : m.guardNatHi ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ k = none := h1
        simp [h1'] at hta_hi
      | some hi =>
        have h1' : m.guardNatHi ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ k = some hi := h1
        simp only [h1', decide_eq_true_eq] at hta_hi
        have hle : s.2.2.1 k ≤ hi := by simpa [h1] using (htStep.2.1 k).2
        have hge : m.guardNatLo a k ≤ s.2.2.1 k := (haNG k).1
        omega
    · cases h2 : m.guardNatHi a k with
      | none => simp [h2] at ha_hi
      | some hi =>
        simp only [h2, decide_eq_true_eq] at ha_hi
        have hle : s.2.2.1 k ≤ hi := by simpa [h2] using (haNG k).2
        have hge : m.guardNatLo ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ k ≤ s.2.2.1 k := (htStep.2.1 k).1
        omega
  · right
    simp only [Bool.and_eq_true] at hdisj
    obtain ⟨⟨⟨hPDisj, hDDisj⟩, hNDisj⟩, hSCompat⟩ := hdisj
    have hP_wr : ∀ i, m.writesPhase (m.tauAct t) i = true → m.readsPhase a i = false := by
      intro i hw
      have hi := finAll_eq_true hPDisj i
      have hw' : m.writesPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hi; exact hi.1.1
    have hP_ww : ∀ i, m.writesPhase (m.tauAct t) i = true → m.writesPhase a i = false := by
      intro i hw
      have hi := finAll_eq_true hPDisj i
      have hw' : m.writesPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hi; exact hi.1.2
    have hP_rw : ∀ i, m.writesPhase a i = true → m.readsPhase (m.tauAct t) i = false := by
      intro i hw
      have hi := finAll_eq_true hPDisj i
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw, Bool.true_and] at hi; exact hi.2
    have hD_wr : ∀ j, m.writesData (m.tauAct t) j = true → m.readsData a j = false := by
      intro j hw
      have hj := finAll_eq_true hDDisj j
      have hw' : m.writesData ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ j = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hj; exact hj.1.1
    have hD_ww : ∀ j, m.writesData (m.tauAct t) j = true → m.writesData a j = false := by
      intro j hw
      have hj := finAll_eq_true hDDisj j
      have hw' : m.writesData ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ j = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hj; exact hj.1.2
    have hD_rw : ∀ j, m.writesData a j = true → m.readsData (m.tauAct t) j = false := by
      intro j hw
      have hj := finAll_eq_true hDDisj j
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw, Bool.true_and] at hj; exact hj.2
    have hN_wr : ∀ k, m.writesNat (m.tauAct t) k = true → m.readsNat a k = false := by
      intro k hw
      have hk := finAll_eq_true hNDisj k
      have hw' : m.writesNat ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ k = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hk; exact hk.1.1
    have hN_ww : ∀ k, m.writesNat (m.tauAct t) k = true → m.writesNat a k = false := by
      intro k hw
      have hk := finAll_eq_true hNDisj k
      have hw' : m.writesNat ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ k = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hk; exact hk.1.2
    have hN_rw : ∀ k, m.writesNat a k = true → m.readsNat (m.tauAct t) k = false := by
      intro k hw
      have hk := finAll_eq_true hNDisj k
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw, Bool.true_and] at hk; exact hk.2
    have hu_rphase : ∀ i, m.readsPhase a i = true → (m.tauApply t s).1 i = s.1 i := by
      intro i hr
      have hnw : m.writesPhase (m.tauAct t) i = false := by
        cases h : m.writesPhase (m.tauAct t) i
        · rfl
        · exfalso; have := hP_wr i h; rw [hr] at this; cases this
      simp [tauApply, hnw]
    have hu_rdata : ∀ j, m.readsData a j = true → (m.tauApply t s).2.1 j = s.2.1 j := by
      intro j hr
      have hnw : m.writesData (m.tauAct t) j = false := by
        cases h : m.writesData (m.tauAct t) j
        · rfl
        · exfalso; have := hD_wr j h; rw [hr] at this; cases this
      simp [tauApply, hnw]
    have hu_rnat : ∀ k, m.readsNat a k = true → (m.tauApply t s).2.2.1 k = s.2.2.1 k := by
      intro k hr
      have hnw : m.writesNat (m.tauAct t) k = false := by
        cases h : m.writesNat (m.tauAct t) k
        · rfl
        · exfalso; have := hN_wr k h; rw [hr] at this; cases this
      simp [tauApply, hnw]
    have hu_rset : ∀ l, m.readsSet a l = true → (m.tauApply t s).2.2.2 l = s.2.2.2 l := by
      intro l hr
      have hl := finAll_eq_true hSCompat l
      have hkeep : m.setOp (m.tauAct t) l = .keep := by
        cases ht_op : m.setOp (m.tauAct t) l <;> cases ha_op : m.setOp a l
        all_goals try rfl
        all_goals (have ht_op' : m.setOp ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ l = _ := ht_op; simp [ht_op', ha_op, hr] at hl)
      simp [tauApply, hkeep]
    have hu_mset : ∀ l x, m.monoReadsSet a l = true → m.setMem x (s.2.2.2 l) → m.setMem x ((m.tauApply t s).2.2.2 l) := by
      intro l x hmr hmem
      have hl := finAll_eq_true hSCompat l
      simp only [tauApply]
      cases ht_op : m.setOp (m.tauAct t) l with
      | keep => exact hmem
      | union => exact m.setMem_cup_left x _ _ hmem
      | other =>
        exfalso
        have ht_op' : m.setOp ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ l = .other := ht_op
        cases ha_op : m.setOp a l <;> simp [ht_op', ha_op, hmr] at hl
    have hu_ms : m.maskState a (m.tauApply t s) = m.maskState a s :=
      m.maskState_congr a s (m.tauApply t s) hu_rphase hu_rdata hu_rnat hu_rset
    have hv_eq_phase : ∀ i, m.writesPhase a i = false → v.1 i = s.1 i := by
      intro i hnw; unfold actionStep at haStep; split at haStep
      · obtain ⟨_, rfl⟩ := haStep; simp [tauApply, tauAct, hnw]
      · obtain ⟨_, _, _, _, _, rfl⟩ := haStep; simp [hnw]
    have hv_eq_data : ∀ j, m.writesData a j = false → v.2.1 j = s.2.1 j := by
      intro j hnw; unfold actionStep at haStep; split at haStep
      · obtain ⟨_, rfl⟩ := haStep; simp [tauApply, tauAct, hnw]
      · obtain ⟨_, _, _, _, _, rfl⟩ := haStep; simp [hnw]
    have hv_eq_nat : ∀ k, m.writesNat a k = false → v.2.2.1 k = s.2.2.1 k := by
      intro k hnw; unfold actionStep at haStep; split at haStep
      · obtain ⟨_, rfl⟩ := haStep; simp [tauApply, tauAct, hnw]
      · obtain ⟨_, _, _, _, _, rfl⟩ := haStep; simp [hnw]
    have hv_eq_set : ∀ l, m.setOp a l = .keep → v.2.2.2 l = s.2.2.2 l := by
      intro l hkeep; unfold actionStep at haStep; split at haStep
      · obtain ⟨_, rfl⟩ := haStep; simp [tauApply, tauAct, hkeep]
      · obtain ⟨_, _, _, _, _, rfl⟩ := haStep; simp [hkeep]
    have hv_rphase : ∀ i, m.readsPhase (m.tauAct t) i = true → v.1 i = s.1 i := by
      intro i hr
      have hnw : m.writesPhase a i = false := by
        cases h : m.writesPhase a i
        · rfl
        · exfalso; have := hP_rw i h; rw [hr] at this; cases this
      exact hv_eq_phase i hnw
    have hv_rdata : ∀ j, m.readsData (m.tauAct t) j = true → v.2.1 j = s.2.1 j := by
      intro j hr
      have hnw : m.writesData a j = false := by
        cases h : m.writesData a j
        · rfl
        · exfalso; have := hD_rw j h; rw [hr] at this; cases this
      exact hv_eq_data j hnw
    have hv_rnat : ∀ k, m.readsNat (m.tauAct t) k = true → v.2.2.1 k = s.2.2.1 k := by
      intro k hr
      have hnw : m.writesNat a k = false := by
        cases h : m.writesNat a k
        · rfl
        · exfalso; have := hN_rw k h; rw [hr] at this; cases this
      exact hv_eq_nat k hnw
    have hv_rset : ∀ l, m.readsSet (m.tauAct t) l = true → v.2.2.2 l = s.2.2.2 l := by
      intro l hr
      have hr' : m.readsSet ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ l = true := hr
      have hl := finAll_eq_true hSCompat l
      have hkeep : m.setOp a l = .keep := by
        cases ht_op : m.setOp (m.tauAct t) l <;> cases ha_op : m.setOp a l
        all_goals try rfl
        all_goals (have ht_op' : m.setOp ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ l = _ := ht_op; simp only [ht_op', ha_op, hr', Bool.not_true, Bool.and_false, Bool.false_and] at hl; cases hl)
      exact hv_eq_set l hkeep
    have hv_mset : ∀ l x, m.monoReadsSet (m.tauAct t) l = true → m.setMem x (s.2.2.2 l) → m.setMem x (v.2.2.2 l) := by
      intro l x hmr hmem
      have hmr' : m.monoReadsSet ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ l = true := hmr
      have hl := finAll_eq_true hSCompat l
      cases ha_op : m.setOp a l with
      | keep => rw [hv_eq_set l ha_op]; exact hmem
      | union =>
        unfold actionStep at haStep; split at haStep
        · obtain ⟨_, rfl⟩ := haStep; simp only [tauApply, tauAct, ha_op]; exact m.setMem_cup_left x _ _ hmem
        · obtain ⟨_, _, _, _, _, rfl⟩ := haStep; simp only [ha_op]; exact m.setMem_cup_left x _ _ hmem
      | other =>
        exfalso
        cases ht_op : m.setOp (m.tauAct t) l <;>
          (have ht_op' : m.setOp ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ l = _ := ht_op; simp only [ht_op', ha_op, hmr', Bool.not_true, Bool.and_false] at hl; cases hl)
    have hv_ms : m.maskState (m.tauAct t) v = m.maskState (m.tauAct t) s :=
      m.maskState_congr (m.tauAct t) s v hv_rphase hv_rdata hv_rnat hv_rset
    have ht_en_v : m.tauEnabled t v :=
      m.tauEnabled_congr t s v hv_rphase hv_rdata hv_rnat hv_rset hv_mset htStep
    refine ⟨m.tauApply t v, ⟨a, ?_⟩, ⟨t, ht_en_v, rfl⟩⟩
    unfold actionStep at haStep ⊢
    split at haStep
    · rename_i hlt
      split
      · have hta2_eq : m.tauAct ⟨a.val, hlt⟩ = a := Fin.ext rfl
        obtain ⟨h2en, hv_def⟩ := haStep
        constructor
        · exact m.tauEnabled_congr ⟨a.val, hlt⟩ s (m.tauApply t s)
            (fun i hr => hu_rphase i (by simpa [hta2_eq] using hr))
            (fun j hr => hu_rdata j (by simpa [hta2_eq] using hr))
            (fun k hr => hu_rnat k (by simpa [hta2_eq] using hr))
            (fun l hr => hu_rset l (by simpa [hta2_eq] using hr))
            (fun l x hmr hmem => hu_mset l x (by simpa [hta2_eq] using hmr) hmem)
            h2en
        · apply Prod.ext
          · funext i
            change (if m.writesPhase (m.tauAct t) i = true then
                (m.tauPhaseExpr t i).eval (fun cid => m.tauCond t cid (m.maskState (m.tauAct t) v))
              else v.1 i) =
              (if m.writesPhase (m.tauAct ⟨a.val, hlt⟩) i = true then
                (m.tauPhaseExpr ⟨a.val, hlt⟩ i).eval (fun cid => m.tauCond ⟨a.val, hlt⟩ cid (m.maskState (m.tauAct ⟨a.val, hlt⟩) (m.tauApply t s)))
              else (m.tauApply t s).1 i)
            rw [hta2_eq, hu_ms, hv_ms]
            by_cases hwt : m.writesPhase (m.tauAct t) i = true
            · have hwa : m.writesPhase a i = false := hP_ww i hwt
              simp [hwt, hwa, tauApply]
            · have hwtf : m.writesPhase (m.tauAct t) i = false := Bool.eq_false_iff.mpr hwt
              rw [hv_def]; simp [hwtf, tauApply, hta2_eq]
          · apply Prod.ext
            · funext j
              change (if m.writesData (m.tauAct t) j = true then
                  m.tauData t (m.maskState (m.tauAct t) v) j
                else v.2.1 j) =
                (if m.writesData (m.tauAct ⟨a.val, hlt⟩) j = true then
                  m.tauData ⟨a.val, hlt⟩ (m.maskState (m.tauAct ⟨a.val, hlt⟩) (m.tauApply t s)) j
                else (m.tauApply t s).2.1 j)
              rw [hta2_eq, hu_ms, hv_ms]
              by_cases hwt : m.writesData (m.tauAct t) j = true
              · have hwa : m.writesData a j = false := hD_ww j hwt
                simp [hwt, hwa, tauApply]
              · have hwtf : m.writesData (m.tauAct t) j = false := Bool.eq_false_iff.mpr hwt
                rw [hv_def]; simp [hwtf, tauApply, hta2_eq]
            · apply Prod.ext
              · funext k
                change (if m.writesNat (m.tauAct t) k = true then
                    match m.tauNatOp t k with
                    | .keep => v.2.2.1 k
                    | .dec d => (m.maskState (m.tauAct t) v).2.2.1 k - d
                    | .inc d => (m.maskState (m.tauAct t) v).2.2.1 k + d
                    | .other => m.tauNatOther t (m.maskState (m.tauAct t) v) k
                  else v.2.2.1 k) =
                  (if m.writesNat (m.tauAct ⟨a.val, hlt⟩) k = true then
                    match m.tauNatOp ⟨a.val, hlt⟩ k with
                    | .keep => (m.tauApply t s).2.2.1 k
                    | .dec d => (m.maskState (m.tauAct ⟨a.val, hlt⟩) (m.tauApply t s)).2.2.1 k - d
                    | .inc d => (m.maskState (m.tauAct ⟨a.val, hlt⟩) (m.tauApply t s)).2.2.1 k + d
                    | .other => m.tauNatOther ⟨a.val, hlt⟩ (m.maskState (m.tauAct ⟨a.val, hlt⟩) (m.tauApply t s)) k
                  else (m.tauApply t s).2.2.1 k)
                rw [hta2_eq, hu_ms, hv_ms]
                by_cases hwt : m.writesNat (m.tauAct t) k = true
                · have hwa : m.writesNat a k = false := hN_ww k hwt
                  have hvk : v.2.2.1 k = s.2.2.1 k := hv_eq_nat k hwa
                  simp [hwt, hwa, hvk, tauApply]
                · have hwtf : m.writesNat (m.tauAct t) k = false := Bool.eq_false_iff.mpr hwt
                  rw [hv_def]; simp [hwtf, tauApply, hta2_eq]
              · funext l
                have hl := finAll_eq_true hSCompat l
                change (match m.setOp (m.tauAct t) l with
                    | .keep => v.2.2.2 l
                    | .union => m.setCup (v.2.2.2 l) (m.tauSetAdd t (m.maskState (m.tauAct t) v) l)
                    | .other => m.tauSetOther t (m.maskState (m.tauAct t) v) l) =
                  (match m.setOp (m.tauAct ⟨a.val, hlt⟩) l with
                    | .keep => (m.tauApply t s).2.2.2 l
                    | .union => m.setCup ((m.tauApply t s).2.2.2 l) (m.tauSetAdd ⟨a.val, hlt⟩ (m.maskState (m.tauAct ⟨a.val, hlt⟩) (m.tauApply t s)) l)
                    | .other => m.tauSetOther ⟨a.val, hlt⟩ (m.maskState (m.tauAct ⟨a.val, hlt⟩) (m.tauApply t s)) l)
                rw [hta2_eq, hu_ms, hv_ms]
                cases ht_op : m.setOp (m.tauAct t) l <;> cases ha_op : m.setOp a l
                · rw [hv_def]; simp [tauApply, hta2_eq, ht_op, ha_op]
                · rw [hv_def]; simp [tauApply, hta2_eq, ht_op, ha_op]
                · rw [hv_def]; simp [tauApply, hta2_eq, ha_op]
                · rw [hv_def]; simp [tauApply, hta2_eq, ht_op, ha_op]
                · rw [hv_def]; simp only [tauApply, hta2_eq, ht_op, ha_op]
                  rw [m.setCup_assoc, m.setCup_comm (m.tauSetAdd ⟨a.val, hlt⟩ _ l), ← m.setCup_assoc]
                · exfalso; have ht_op' : m.setOp ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ l = .union := ht_op
                  simp [ht_op', ha_op] at hl
                · simp [tauApply, ht_op]
                · exfalso; have ht_op' : m.setOp ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ l = .other := ht_op
                  simp [ht_op', ha_op] at hl
                · exfalso; have ht_op' : m.setOp ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ l = .other := ht_op
                  simp [ht_op', ha_op] at hl
      · rename_i h'; exact False.elim (h' hlt)
    · rename_i hnlt
      split
      · rename_i h'; exact False.elim (hnlt h')
      · obtain ⟨w, hpgA, hngA, hguardA, hmonoA, hv_def⟩ := haStep
        have ⟨hpgA', hngA'⟩ := m.guards_congr a s (m.tauApply t s) hu_rphase hu_rnat hpgA hngA
        refine ⟨w, hpgA', hngA', ?_, ?_, ?_⟩
        · rw [hu_ms]; exact hguardA
        · rw [hu_ms]
          refine MonoGuard.eval_mono (fun l x hmem => ?_) _ hmonoA
          unfold maskSet at hmem ⊢
          by_cases hmr : m.monoReadsSet a l = true
          · simp only [hmr, ite_true] at hmem ⊢
            exact hu_mset l x hmr hmem
          · simp only [hmr, Bool.false_eq_true, ite_false] at hmem ⊢
            exact hmem
        · apply Prod.ext
          · funext i
            change (if m.writesPhase (m.tauAct t) i = true then
                (m.tauPhaseExpr t i).eval (fun cid => m.tauCond t cid (m.maskState (m.tauAct t) v))
              else v.1 i) =
              (if m.writesPhase a i = true then
                m.actPhase a w (m.maskState a (m.tauApply t s)) i
              else (m.tauApply t s).1 i)
            rw [hu_ms, hv_ms]
            by_cases hwt : m.writesPhase (m.tauAct t) i = true
            · have hwa : m.writesPhase a i = false := hP_ww i hwt
              simp [hwt, hwa, tauApply]
            · have hwtf : m.writesPhase (m.tauAct t) i = false := Bool.eq_false_iff.mpr hwt
              rw [hv_def]; simp [hwtf, tauApply]
          · apply Prod.ext
            · funext j
              change (if m.writesData (m.tauAct t) j = true then
                  m.tauData t (m.maskState (m.tauAct t) v) j
                else v.2.1 j) =
                (if m.writesData a j = true then
                  m.actData a w (m.maskState a (m.tauApply t s)) j
                else (m.tauApply t s).2.1 j)
              rw [hu_ms, hv_ms]
              by_cases hwt : m.writesData (m.tauAct t) j = true
              · have hwa : m.writesData a j = false := hD_ww j hwt
                simp [hwt, hwa, tauApply]
              · have hwtf : m.writesData (m.tauAct t) j = false := Bool.eq_false_iff.mpr hwt
                rw [hv_def]; simp [hwtf, tauApply]
            · apply Prod.ext
              · funext k
                change (if m.writesNat (m.tauAct t) k = true then
                    match m.tauNatOp t k with
                    | .keep => v.2.2.1 k
                    | .dec d => (m.maskState (m.tauAct t) v).2.2.1 k - d
                    | .inc d => (m.maskState (m.tauAct t) v).2.2.1 k + d
                    | .other => m.tauNatOther t (m.maskState (m.tauAct t) v) k
                  else v.2.2.1 k) =
                  (if m.writesNat a k = true then
                    m.actNat a w (m.maskState a (m.tauApply t s)) k
                  else (m.tauApply t s).2.2.1 k)
                rw [hu_ms, hv_ms]
                by_cases hwt : m.writesNat (m.tauAct t) k = true
                · have hwa : m.writesNat a k = false := hN_ww k hwt
                  have hvk : v.2.2.1 k = s.2.2.1 k := hv_eq_nat k hwa
                  simp [hwt, hwa, hvk, tauApply]
                · have hwtf : m.writesNat (m.tauAct t) k = false := Bool.eq_false_iff.mpr hwt
                  rw [hv_def]; simp [hwtf, tauApply]
              · funext l
                have hl := finAll_eq_true hSCompat l
                change (match m.setOp (m.tauAct t) l with
                    | .keep => v.2.2.2 l
                    | .union => m.setCup (v.2.2.2 l) (m.tauSetAdd t (m.maskState (m.tauAct t) v) l)
                    | .other => m.tauSetOther t (m.maskState (m.tauAct t) v) l) =
                  (match m.setOp a l with
                    | .keep => (m.tauApply t s).2.2.2 l
                    | .union => m.setCup ((m.tauApply t s).2.2.2 l) (m.actSetAdd a w (m.maskState a (m.tauApply t s)) l)
                    | .other => m.actSetOther a w (m.maskState a (m.tauApply t s)) l)
                rw [hu_ms, hv_ms]
                cases ht_op : m.setOp (m.tauAct t) l <;> cases ha_op : m.setOp a l
                · rw [hv_def]; simp [tauApply, ht_op, ha_op]
                · rw [hv_def]; simp [tauApply, ht_op, ha_op]
                · rw [hv_def]; simp [ha_op]
                · rw [hv_def]; simp [tauApply, ht_op, ha_op]
                · rw [hv_def]; simp only [tauApply, ht_op, ha_op]
                  rw [m.setCup_assoc, m.setCup_comm (m.actSetAdd a w _ l), ← m.setCup_assoc]
                · exfalso; have ht_op' : m.setOp ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ l = .union := ht_op
                  simp [ht_op', ha_op] at hl
                · simp [tauApply, ht_op]
                · exfalso; have ht_op' : m.setOp ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ l = .other := ht_op
                  simp [ht_op', ha_op] at hl
                · exfalso; have ht_op' : m.setOp ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ l = .other := ht_op
                  simp [ht_op', ha_op] at hl

private theorem diamond_constrained_aux (s u v : State V SV PCount PhaseCount DCount NCount SCount)
    (hsu : m.tauAll s u) (hsv : m.constrainedConcrete.next s v) :
    (v = u) ∨
    (∃ w, m.constrainedConcrete.next u w ∧ m.tauAll v w ∧
      (m.constrainedConcrete.actionConstraint s v ↔ m.constrainedConcrete.actionConstraint u w) ∧
      (m.constrainedConcrete.actionSafe s v ↔ m.constrainedConcrete.actionSafe u w)) := by
  rcases m.diamond_aux s u v hsu hsv with rfl | ⟨w, huw, hvw⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨w, huw, hvw, ?_, ?_⟩
    · change m.actionConstraintPred (m.actConsView s) (m.actConsView v) ↔
        m.actionConstraintPred (m.actConsView u) (m.actConsView w)
      rw [m.tau_actConsView_eq s u hsu, m.tau_actConsView_eq v w hvw]
    · change m.actionSafePred (m.actSafeView s) (m.actSafeView v) ↔
        m.actionSafePred (m.actSafeView u) (m.actSafeView w)
      rw [m.tau_actSafeView_eq s u hsu, m.tau_actSafeView_eq v w hvw]

theorem certificate : ConfluenceCert m.concrete m.tauAll m.tauPrio m.measure :=
  ⟨m.tauPrio_sub_aux, m.tau_sub_aux, m.tau_det_aux, m.tau_wf_aux, m.diamond_aux, m.tau_safe_bwd_aux⟩

theorem constrainedCertificate :
    ConstrainedConfluenceCert m.constrainedConcrete m.tauAll m.tauPrio m.measure :=
  ⟨m.certificate, m.tau_constraint_iff_aux, m.tau_actionConstraint_aux, m.tau_actionSafe_aux, m.diamond_constrained_aux⟩

theorem optimization_correct :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ s, Reachable m.reduced s → m.reduced.safe s) :=
  confluence_safety_iff m.certificate

theorem specification_correct :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ s, Reachable (withStuttering m.reduced) s → m.reduced.safe s) :=
  confluence_specification_iff m.certificate

theorem counterexample_lifts {s : State V SV PCount PhaseCount DCount NCount SCount}
    (hr : Reachable m.reduced s) (bad : ¬ m.reduced.safe s) :
    Reachable m.concrete s ∧ ¬ m.concrete.safe s :=
  confluence_counterexample_lifts m.certificate hr bad

theorem deadlock_preserved :
    (∃ s, Reachable m.concrete s ∧ ¬ ∃ t, m.concrete.next s t) ↔
    (∃ s, Reachable m.reduced s ∧ ¬ ∃ t, m.reduced.next s t) :=
  confluence_deadlock_iff m.certificate

theorem constrained_optimization_correct :
    ConstrainedSafe m.constrainedConcrete ↔ ConstrainedSafe m.constrainedReduced :=
  constrained_confluence_safety_iff m.constrainedCertificate

theorem constrained_init_counterexample_lifts
    {s : State V SV PCount PhaseCount DCount NCount SCount}
    (hs : m.constrainedReduced.initial s)
    (bad : ¬ (m.constrainedReduced.safe s ∧ m.constrainedReduced.initSafe s)) :
    m.constrainedConcrete.initial s ∧ ¬ (m.constrainedConcrete.safe s ∧ m.constrainedConcrete.initSafe s) :=
  constrained_confluence_init_counterexample_lifts m.constrainedCertificate hs bad

theorem constrained_step_counterexample_lifts
    {s t : State V SV PCount PhaseCount DCount NCount SCount}
    (hs : AdmittedReachable m.constrainedReduced s)
    (hst : m.constrainedReduced.next s t)
    (bad : ¬ (m.constrainedReduced.safe t ∧ m.constrainedReduced.actionSafe s t)) :
    AdmittedReachable m.constrainedConcrete s ∧ m.constrainedConcrete.next s t ∧
      ¬ (m.constrainedConcrete.safe t ∧ m.constrainedConcrete.actionSafe s t) :=
  constrained_confluence_step_counterexample_lifts m.constrainedCertificate hs hst bad

theorem admitted_deadlock_preserved :
    (∃ s, AdmittedReachable m.constrainedConcrete s ∧ ¬ ∃ t, m.constrainedConcrete.next s t) ↔
    (∃ s, AdmittedReachable m.constrainedReduced s ∧ ¬ ∃ t, m.constrainedReduced.next s t) :=
  constrained_confluence_deadlock_iff m.constrainedCertificate

end SlotModel
end
end TlxOptimization.ConfluenceRule

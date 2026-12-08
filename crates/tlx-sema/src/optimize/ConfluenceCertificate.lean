/- Well-founded tau-confluence action prioritization for unconstrained safety.
   Proves safety, stuttering safety, counterexample lifting, and deadlock
   preservation directly over `System State` (`Rules.lean`) without assuming
   diamond, termination, or observation-preservation obligations as premises. -/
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

/-- Well-founded tau-confluence certificate over `System S`.
    `tauAll` is the union of certified confluent internal actions;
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
   Slot-based disjunctive action model (`SlotModel`).
   Connects lowered phase slots, opaque data slots, and natural counter slots
   to `ConfluenceCert` using kernel-checked (`decide`) finite read/write,
   mutual-exclusion, measure-decrease, and observation-equivalence tables.
   --------------------------------------------------------------------------- -/

abbrev State (V : Type) (PCount PhaseCount DCount NCount : Nat) :=
  (Fin PCount → Fin PhaseCount) × (Fin DCount → V) × (Fin NCount → Nat)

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

structure SlotSpec (PCount PhaseCount DCount NCount ActCount TauCount : Nat) where
  tauLe : TauCount ≤ ActCount
  defaultPhase : Fin PhaseCount
  -- Per-action slot read/write masks (actions `0 .. TauCount-1` are prioritized tau actions).
  readsPhase : Fin ActCount → Fin PCount → Bool
  writesPhase : Fin ActCount → Fin PCount → Bool
  readsData : Fin ActCount → Fin DCount → Bool
  writesData : Fin ActCount → Fin DCount → Bool
  readsNat : Fin ActCount → Fin NCount → Bool
  writesNat : Fin ActCount → Fin NCount → Bool
  -- Optional exact phase guard per action and phase slot (used for mutual exclusion and measure proofs).
  guardPhase : Fin ActCount → Fin PCount → Option (Fin PhaseCount)
  -- Phase ranks and nat measure kinds for well-foundedness.
  phaseRank : Fin PCount → Fin PhaseCount → Nat
  natMeasureKind : Fin NCount → NatMeasureKind
  -- Tau phase/nat update descriptors.
  tauPhaseExpr : Fin TauCount → Fin PCount → PhaseExpr PhaseCount
  tauNatOp : Fin TauCount → Fin NCount → TauNatOp
  -- Observation mask/classification for invariants.
  obsPhaseClass : Fin PCount → Fin PhaseCount → Nat
  obsData : Fin DCount → Bool
  obsNat : Fin NCount → Bool
  -- Kernel-checked structural obligations (discharged by `decide` on each lowered instance).
  guardReadsOk :
    finAll ActCount (fun a =>
      finAll PCount (fun i =>
        match guardPhase a i with
        | none => true
        | some _ => readsPhase a i)) = true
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
          match guardPhase ta i, guardPhase a i with
          | some p1, some p2 => decide (p1 ≠ p2)
          | _, _ => false) ||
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
            !(writesNat a k && readsNat ta k))))) = true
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
    finAll TauCount (fun t =>
      let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt tauLe⟩
      let phaseOk :=
        finAll PCount (fun i =>
          if writesPhase ta i then
            finAll PhaseCount (fun p => decide (obsPhaseClass i p = obsPhaseClass i defaultPhase)) ||
            match guardPhase ta i with
            | some src => (tauPhaseExpr t i).allTargets (fun dst => decide (obsPhaseClass i dst = obsPhaseClass i src))
            | none => false
          else true)
      let dataOk := finAll DCount (fun j => !(writesData ta j && obsData j))
      let natOk := finAll NCount (fun k => !(writesNat ta k && obsNat k))
      phaseOk && dataOk && natOk) = true

structure SlotModel (V W : Type) (PCount PhaseCount DCount NCount ActCount TauCount : Nat)
    extends SlotSpec PCount PhaseCount DCount NCount ActCount TauCount where
  defaultVal : V
  -- Semantic leaves (total over masked read views).
  initial : State V PCount PhaseCount DCount NCount → Prop
  tauGuard : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → Prop
  tauCond : Fin TauCount → Nat → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → Prop
  tauData : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → Fin DCount → V
  tauNatOther : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → Fin NCount → Nat
  actGuard : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → Prop
  actPhase : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → Fin PCount → Fin PhaseCount
  actData : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → Fin DCount → V
  actNat : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → Fin NCount → Nat
  observe : (Fin PCount → Nat) → (Fin DCount → V) → (Fin NCount → Nat) → Prop

namespace SlotModel
variable {V W : Type} {PCount PhaseCount DCount NCount ActCount TauCount : Nat}
variable (m : SlotModel V W PCount PhaseCount DCount NCount ActCount TauCount)

def tauAct (t : Fin TauCount) : Fin ActCount :=
  ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩

def maskPhase (mask : Fin PCount → Bool) (p : Fin PCount → Fin PhaseCount) : Fin PCount → Fin PhaseCount :=
  fun i => if mask i then p i else m.defaultPhase

def maskData (mask : Fin DCount → Bool) (d : Fin DCount → V) : Fin DCount → V :=
  fun j => if mask j then d j else m.defaultVal

def phaseGuardHolds (a : Fin ActCount) (p : Fin PCount → Fin PhaseCount) : Prop :=
  ∀ i ph, m.guardPhase a i = some ph → p i = ph

def tauNatGuard (t : Fin TauCount) (n : Fin NCount → Nat) : Prop :=
  ∀ k, match m.natMeasureKind k, m.tauNatOp t k with
    | .direct, .dec d => d ≤ n k
    | .toBound b, .inc d => n k + d ≤ b
    | _, _ => True

def tauEnabled (t : Fin TauCount) (s : State V PCount PhaseCount DCount NCount) : Prop :=
  let ta := m.tauAct t
  m.phaseGuardHolds ta s.1 ∧
  m.tauNatGuard t s.2.2 ∧
  m.tauGuard t
    (m.maskPhase (m.readsPhase ta) s.1)
    (m.maskData (m.readsData ta) s.2.1)
    (maskNat (m.readsNat ta) s.2.2)

def tauApply (t : Fin TauCount) (s : State V PCount PhaseCount DCount NCount) :
    State V PCount PhaseCount DCount NCount :=
  let ta := m.tauAct t
  let mp := m.maskPhase (m.readsPhase ta) s.1
  let md := m.maskData (m.readsData ta) s.2.1
  let mn := maskNat (m.readsNat ta) s.2.2
  ( fun i => if m.writesPhase ta i then (m.tauPhaseExpr t i).eval (fun cid => m.tauCond t cid mp md mn) else s.1 i,
    fun j => if m.writesData ta j then m.tauData t mp md mn j else s.2.1 j,
    fun k => if m.writesNat ta k then
      match m.tauNatOp t k with
      | .keep => s.2.2 k
      | .dec d => mn k - d
      | .inc d => mn k + d
      | .other => m.tauNatOther t mp md mn k
    else s.2.2 k )

def tauStep (t : Fin TauCount) (s u : State V PCount PhaseCount DCount NCount) : Prop :=
  m.tauEnabled t s ∧ u = m.tauApply t s

def nonTauStep (a : Fin ActCount) (s u : State V PCount PhaseCount DCount NCount) : Prop :=
  ∃ w : W,
    m.phaseGuardHolds a s.1 ∧
    m.actGuard a w
      (m.maskPhase (m.readsPhase a) s.1)
      (m.maskData (m.readsData a) s.2.1)
      (maskNat (m.readsNat a) s.2.2) ∧
    u = ( fun i => if m.writesPhase a i then m.actPhase a w (m.maskPhase (m.readsPhase a) s.1) (m.maskData (m.readsData a) s.2.1) (maskNat (m.readsNat a) s.2.2) i else s.1 i,
          fun j => if m.writesData a j then m.actData a w (m.maskPhase (m.readsPhase a) s.1) (m.maskData (m.readsData a) s.2.1) (maskNat (m.readsNat a) s.2.2) j else s.2.1 j,
          fun k => if m.writesNat a k then m.actNat a w (m.maskPhase (m.readsPhase a) s.1) (m.maskData (m.readsData a) s.2.1) (maskNat (m.readsNat a) s.2.2) k else s.2.2 k )

def actionStep (a : Fin ActCount) (s u : State V PCount PhaseCount DCount NCount) : Prop :=
  if h : a.val < TauCount then
    m.tauStep ⟨a.val, h⟩ s u
  else
    m.nonTauStep a s u

def tauAll (s u : State V PCount PhaseCount DCount NCount) : Prop :=
  ∃ t : Fin TauCount, m.tauStep t s u

def tauPrio (s u : State V PCount PhaseCount DCount NCount) : Prop :=
  ∃ t : Fin TauCount, m.tauStep t s u ∧ ∀ t' : Fin TauCount, t'.val < t.val → ¬ m.tauEnabled t' s

def measure (s : State V PCount PhaseCount DCount NCount) : Nat :=
  foldlAdd (fun i => m.phaseRank i (s.1 i)) (List.finRange PCount) +
  foldlAdd (fun k => (m.natMeasureKind k).eval (s.2.2 k)) (List.finRange NCount)

def obsView (s : State V PCount PhaseCount DCount NCount) :
    (Fin PCount → Nat) × (Fin DCount → V) × (Fin NCount → Nat) :=
  ( fun i => m.obsPhaseClass i (s.1 i),
    fun j => if m.obsData j then s.2.1 j else m.defaultVal,
    fun k => if m.obsNat k then s.2.2 k else 0 )

def concrete : System (State V PCount PhaseCount DCount NCount) where
  initial := m.initial
  next s t := ∃ a : Fin ActCount, m.actionStep a s t
  safe s := let v := m.obsView s; m.observe v.1 v.2.1 v.2.2

def reduced : System (State V PCount PhaseCount DCount NCount) :=
  ConfluenceRule.reduced m.concrete m.tauPrio

private theorem tauStep_is_actionStep (t : Fin TauCount)
    (s u : State V PCount PhaseCount DCount NCount) (h : m.tauStep t s u) :
    m.actionStep (m.tauAct t) s u := by
  unfold actionStep tauAct
  split
  · exact h
  · rename_i h'
    exact False.elim (h' t.isLt)

private theorem tauPrio_sub_aux (s u : State V PCount PhaseCount DCount NCount)
    (h : m.tauPrio s u) : m.tauAll s u := by
  obtain ⟨t, ht, _⟩ := h
  exact ⟨t, ht⟩

private theorem tau_sub_aux (s u : State V PCount PhaseCount DCount NCount)
    (h : m.tauAll s u) : m.concrete.next s u := by
  obtain ⟨t, ht⟩ := h
  exact ⟨m.tauAct t, m.tauStep_is_actionStep t s u ht⟩

private theorem tau_det_aux (s u₁ u₂ : State V PCount PhaseCount DCount NCount)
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

private theorem tau_wf_aux (s u : State V PCount PhaseCount DCount NCount)
    (h : m.tauAll s u) : m.measure u < m.measure s := by
  obtain ⟨t, ⟨hpg, hng, _⟩, rfl⟩ := h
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
      · have hz1 : m.phaseRank i ((m.tauPhaseExpr t i).eval (fun cid => m.tauCond t cid
            (m.maskPhase (m.readsPhase (m.tauAct t)) s.1)
            (m.maskData (m.readsData (m.tauAct t)) s.2.1)
            (maskNat (m.readsNat (m.tauAct t)) s.2.2))) = 0 :=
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
          have hsrc : s.1 i = src := hpg i src hgp
          rw [hsrc]
          exact decide_eq_true_eq.mp (PhaseExpr.eval_satisfies _ _ _ hguard)
    · have hwf : m.writesPhase (m.tauAct t) i = false := Bool.eq_false_iff.mpr hw
      simp [tauApply, hwf]
  have hNatLe : ∀ k ∈ List.finRange NCount,
      (m.natMeasureKind k).eval ((m.tauApply t s).2.2 k) ≤ (m.natMeasureKind k).eval (s.2.2 k) := by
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
          simp only [NatMeasureKind.eval, maskNat, hrn, ite_true]
          omega
        | keep | inc _ | other => simp [hmk, hop] at hk
      | toBound b =>
        cases hop : m.tauNatOp t k with
        | inc d =>
          simp only [hop, Bool.and_eq_true] at hcons
          have hrn : m.readsNat (m.tauAct t) k = true := hcons.2
          simp only [NatMeasureKind.eval, maskNat, hrn, ite_true]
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
          have hsrc : s.1 i = src := hpg i src hgp
          simp only [tauApply, hw, ite_true, hsrc]
          exact decide_eq_true_eq.mp (PhaseExpr.eval_satisfies _ _ _ hi)
      · have hwf : m.writesPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = false :=
          Bool.eq_false_iff.mpr hw
        simp [hwf] at hi
    omega
  · obtain ⟨k, hk⟩ := finAny_eq_true hNStrict
    have hNLt : foldlAdd (fun k => (m.natMeasureKind k).eval ((m.tauApply t s).2.2 k)) (List.finRange NCount) <
        foldlAdd (fun k => (m.natMeasureKind k).eval (s.2.2 k)) (List.finRange NCount) := by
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
            simp only [tauApply, hw, ite_true, hop, NatMeasureKind.eval, maskNat, hrn]
            omega
          | keep | inc _ | other => simp [hmk, hop] at hk
        | toBound b =>
          cases hop : m.tauNatOp t k with
          | inc d =>
            simp only [hmk, hop, decide_eq_true_eq] at hk hgk
            simp only [hop, Bool.and_eq_true] at hcons
            have hrn : m.readsNat (m.tauAct t) k = true := hcons.2
            simp only [tauApply, hw, ite_true, hop, NatMeasureKind.eval, maskNat, hrn]
            omega
          | keep | dec _ | other => simp [hmk, hop] at hk
      · have hwf : m.writesNat ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ k = false :=
          Bool.eq_false_iff.mpr hw
        simp [hwf] at hk
    omega

private theorem tau_safe_bwd_aux (s u : State V PCount PhaseCount DCount NCount)
    (h : m.tauAll s u) (hsu : m.concrete.safe u) : m.concrete.safe s := by
  obtain ⟨t, ⟨hpg, _, _⟩, rfl⟩ := h
  have hall := finAll_eq_true m.allObsPreserved t
  simp only [Bool.and_eq_true] at hall
  obtain ⟨⟨hPhaseOk, hDataOk⟩, hNatOk⟩ := hall
  have hobs : m.obsView (m.tauApply t s) = m.obsView s := by
    unfold obsView
    apply Prod.ext
    · funext i
      have hi := finAll_eq_true hPhaseOk i
      by_cases hw : m.writesPhase (m.tauAct t) i = true
      · have hw' : m.writesPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = true := hw
        simp only [hw', ite_true, Bool.or_eq_true] at hi
        simp only [tauApply, hw, ite_true]
        rcases hi with hconst | hguard
        · have h1 : m.obsPhaseClass i ((m.tauPhaseExpr t i).eval (fun cid => m.tauCond t cid
              (m.maskPhase (m.readsPhase (m.tauAct t)) s.1)
              (m.maskData (m.readsData (m.tauAct t)) s.2.1)
              (maskNat (m.readsNat (m.tauAct t)) s.2.2))) = m.obsPhaseClass i m.defaultPhase :=
            decide_eq_true_eq.mp (finAll_eq_true hconst _)
          have h2 : m.obsPhaseClass i (s.1 i) = m.obsPhaseClass i m.defaultPhase :=
            decide_eq_true_eq.mp (finAll_eq_true hconst (s.1 i))
          exact h1.trans h2.symm
        · cases hgp : m.guardPhase (m.tauAct t) i with
          | none =>
            have hgp' : m.guardPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = none := hgp
            simp [hgp'] at hguard
          | some src =>
            have hgp' : m.guardPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = some src := hgp
            simp only [hgp'] at hguard
            have hsrc : s.1 i = src := hpg i src hgp
            rw [hsrc]
            exact decide_eq_true_eq.mp (PhaseExpr.eval_satisfies _ _ _ hguard)
      · have hwf : m.writesPhase (m.tauAct t) i = false := Bool.eq_false_iff.mpr hw
        simp [tauApply, hwf]
    · apply Prod.ext
      · funext j
        have hj := finAll_eq_true hDataOk j
        by_cases ho : m.obsData j = true
        · simp only [ho, Bool.and_true, Bool.not_eq_true'] at hj
          have hj' : m.writesData (m.tauAct t) j = false := hj
          simp [tauApply, ho, hj']
        · have hof : m.obsData j = false := Bool.eq_false_iff.mpr ho
          simp [hof]
      · funext k
        have hk := finAll_eq_true hNatOk k
        by_cases ho : m.obsNat k = true
        · simp only [ho, Bool.and_true, Bool.not_eq_true'] at hk
          have hk' : m.writesNat (m.tauAct t) k = false := hk
          simp [tauApply, ho, hk']
        · have hof : m.obsNat k = false := Bool.eq_false_iff.mpr ho
          simp [hof]
  change m.observe (m.obsView s).1 (m.obsView s).2.1 (m.obsView s).2.2
  rw [← hobs]
  exact hsu

private theorem tauEnabled_congr (t : Fin TauCount)
    (s v : State V PCount PhaseCount DCount NCount)
    (hp : ∀ i, m.readsPhase (m.tauAct t) i = true → v.1 i = s.1 i)
    (hd : ∀ j, m.readsData (m.tauAct t) j = true → v.2.1 j = s.2.1 j)
    (hn : ∀ k, m.readsNat (m.tauAct t) k = true → v.2.2 k = s.2.2 k)
    (h : m.tauEnabled t s) : m.tauEnabled t v := by
  have hmp : m.maskPhase (m.readsPhase (m.tauAct t)) v.1 = m.maskPhase (m.readsPhase (m.tauAct t)) s.1 := by
    funext i
    unfold maskPhase
    by_cases hr : m.readsPhase (m.tauAct t) i = true
    · simp [hr, hp i hr]
    · simp [hr]
  have hmd : m.maskData (m.readsData (m.tauAct t)) v.2.1 = m.maskData (m.readsData (m.tauAct t)) s.2.1 := by
    funext j
    unfold maskData
    by_cases hr : m.readsData (m.tauAct t) j = true
    · simp [hr, hd j hr]
    · simp [hr]
  have hmn : maskNat (m.readsNat (m.tauAct t)) v.2.2 = maskNat (m.readsNat (m.tauAct t)) s.2.2 := by
    funext k
    unfold maskNat
    by_cases hr : m.readsNat (m.tauAct t) k = true
    · simp [hr, hn k hr]
    · simp [hr]
  refine ⟨?_, ?_, ?_⟩
  · intro i ph hgp
    have hr : m.readsPhase (m.tauAct t) i = true := by
      have := finAll_eq_true (finAll_eq_true m.guardReadsOk (m.tauAct t)) i
      simpa [hgp] using this
    rw [hp i hr]
    exact h.1 i ph hgp
  · intro k
    have hcons := finAll_eq_true (finAll_eq_true m.tauNatConsistent t) k
    have hgk := h.2.1 k
    cases hmk : m.natMeasureKind k <;> cases hop : m.tauNatOp t k
    all_goals try exact trivial
    · simp only [hop, Bool.and_eq_true] at hcons
      rw [hn k hcons.2]
      simpa [hmk, hop] using hgk
    · simp only [hop, Bool.and_eq_true] at hcons
      rw [hn k hcons.2]
      simpa [hmk, hop] using hgk
  · rw [hmp, hmd, hmn]
    exact h.2.2

private theorem diamond_aux (s u v : State V PCount PhaseCount DCount NCount)
    (hsu : m.tauAll s u) (hsv : m.concrete.next s v) :
    (v = u) ∨ (∃ w, m.concrete.next u w ∧ m.tauAll v w) := by
  obtain ⟨t, htStep, hu_eq⟩ := hsu
  subst hu_eq
  obtain ⟨a, haStep⟩ := hsv
  have hcomm := finAll_eq_true (finAll_eq_true m.allCommute t) a
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcomm
  rcases hcomm with (heq | hmutex) | hdisj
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
    obtain ⟨i, hi⟩ := finAny_eq_true hmutex
    have haGuard : m.phaseGuardHolds a s.1 := by
      unfold actionStep at haStep
      split at haStep
      · exact haStep.1.1
      · obtain ⟨_, hg, _, _⟩ := haStep
        exact hg
    cases h1 : m.guardPhase (m.tauAct t) i with
    | none =>
      have h1' : m.guardPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = none := h1
      simp [h1'] at hi
    | some p1 =>
      have h1' : m.guardPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = some p1 := h1
      cases h2 : m.guardPhase a i with
      | none => simp [h1', h2] at hi
      | some p2 =>
        simp only [h1', h2, decide_eq_true_eq] at hi
        have hs1 : s.1 i = p1 := htStep.1 i p1 h1
        have hs2 : s.1 i = p2 := haGuard i p2 h2
        exact hi (hs1.symm.trans hs2)
  · right
    simp only [Bool.and_eq_true] at hdisj
    obtain ⟨⟨hPDisj, hDDisj⟩, hNDisj⟩ := hdisj
    have hP_wr : ∀ i, m.writesPhase (m.tauAct t) i = true → m.readsPhase a i = false := by
      intro i hw
      have hi := finAll_eq_true hPDisj i
      have hw' : m.writesPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hi
      exact hi.1.1
    have hP_ww : ∀ i, m.writesPhase (m.tauAct t) i = true → m.writesPhase a i = false := by
      intro i hw
      have hi := finAll_eq_true hPDisj i
      have hw' : m.writesPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hi
      exact hi.1.2
    have hP_rw : ∀ i, m.writesPhase a i = true → m.readsPhase (m.tauAct t) i = false := by
      intro i hw
      have hi := finAll_eq_true hPDisj i
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw, Bool.true_and] at hi
      exact hi.2
    have hD_wr : ∀ j, m.writesData (m.tauAct t) j = true → m.readsData a j = false := by
      intro j hw
      have hj := finAll_eq_true hDDisj j
      have hw' : m.writesData ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ j = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hj
      exact hj.1.1
    have hD_ww : ∀ j, m.writesData (m.tauAct t) j = true → m.writesData a j = false := by
      intro j hw
      have hj := finAll_eq_true hDDisj j
      have hw' : m.writesData ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ j = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hj
      exact hj.1.2
    have hD_rw : ∀ j, m.writesData a j = true → m.readsData (m.tauAct t) j = false := by
      intro j hw
      have hj := finAll_eq_true hDDisj j
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw, Bool.true_and] at hj
      exact hj.2
    have hN_wr : ∀ k, m.writesNat (m.tauAct t) k = true → m.readsNat a k = false := by
      intro k hw
      have hk := finAll_eq_true hNDisj k
      have hw' : m.writesNat ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ k = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hk
      exact hk.1.1
    have hN_ww : ∀ k, m.writesNat (m.tauAct t) k = true → m.writesNat a k = false := by
      intro k hw
      have hk := finAll_eq_true hNDisj k
      have hw' : m.writesNat ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ k = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hk
      exact hk.1.2
    have hN_rw : ∀ k, m.writesNat a k = true → m.readsNat (m.tauAct t) k = false := by
      intro k hw
      have hk := finAll_eq_true hNDisj k
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw, Bool.true_and] at hk
      exact hk.2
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
    have hu_rnat : ∀ k, m.readsNat a k = true → (m.tauApply t s).2.2 k = s.2.2 k := by
      intro k hr
      have hnw : m.writesNat (m.tauAct t) k = false := by
        cases h : m.writesNat (m.tauAct t) k
        · rfl
        · exfalso; have := hN_wr k h; rw [hr] at this; cases this
      simp [tauApply, hnw]
    have hu_mp : m.maskPhase (m.readsPhase a) (m.tauApply t s).1 = m.maskPhase (m.readsPhase a) s.1 := by
      funext i
      unfold maskPhase
      by_cases hr : m.readsPhase a i = true
      · simp [hr, hu_rphase i hr]
      · simp [hr]
    have hu_md : m.maskData (m.readsData a) (m.tauApply t s).2.1 = m.maskData (m.readsData a) s.2.1 := by
      funext j
      unfold maskData
      by_cases hr : m.readsData a j = true
      · simp [hr, hu_rdata j hr]
      · simp [hr]
    have hu_mn : maskNat (m.readsNat a) (m.tauApply t s).2.2 = maskNat (m.readsNat a) s.2.2 := by
      funext k
      unfold maskNat
      by_cases hr : m.readsNat a k = true
      · simp [hr, hu_rnat k hr]
      · simp [hr]
    have hv_eq_phase : ∀ i, m.writesPhase a i = false → v.1 i = s.1 i := by
      intro i hnw
      unfold actionStep at haStep
      split at haStep
      · obtain ⟨_, rfl⟩ := haStep
        simp [tauApply, tauAct, hnw]
      · obtain ⟨_, _, _, rfl⟩ := haStep
        simp [hnw]
    have hv_eq_data : ∀ j, m.writesData a j = false → v.2.1 j = s.2.1 j := by
      intro j hnw
      unfold actionStep at haStep
      split at haStep
      · obtain ⟨_, rfl⟩ := haStep
        simp [tauApply, tauAct, hnw]
      · obtain ⟨_, _, _, rfl⟩ := haStep
        simp [hnw]
    have hv_eq_nat : ∀ k, m.writesNat a k = false → v.2.2 k = s.2.2 k := by
      intro k hnw
      unfold actionStep at haStep
      split at haStep
      · obtain ⟨_, rfl⟩ := haStep
        simp [tauApply, tauAct, hnw]
      · obtain ⟨_, _, _, rfl⟩ := haStep
        simp [hnw]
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
    have hv_rnat : ∀ k, m.readsNat (m.tauAct t) k = true → v.2.2 k = s.2.2 k := by
      intro k hr
      have hnw : m.writesNat a k = false := by
        cases h : m.writesNat a k
        · rfl
        · exfalso; have := hN_rw k h; rw [hr] at this; cases this
      exact hv_eq_nat k hnw
    have hv_mp : m.maskPhase (m.readsPhase (m.tauAct t)) v.1 = m.maskPhase (m.readsPhase (m.tauAct t)) s.1 := by
      funext i
      unfold maskPhase
      by_cases hr : m.readsPhase (m.tauAct t) i = true
      · simp [hr, hv_rphase i hr]
      · simp [hr]
    have hv_md : m.maskData (m.readsData (m.tauAct t)) v.2.1 = m.maskData (m.readsData (m.tauAct t)) s.2.1 := by
      funext j
      unfold maskData
      by_cases hr : m.readsData (m.tauAct t) j = true
      · simp [hr, hv_rdata j hr]
      · simp [hr]
    have hv_mn : maskNat (m.readsNat (m.tauAct t)) v.2.2 = maskNat (m.readsNat (m.tauAct t)) s.2.2 := by
      funext k
      unfold maskNat
      by_cases hr : m.readsNat (m.tauAct t) k = true
      · simp [hr, hv_rnat k hr]
      · simp [hr]
    have ht_en_v : m.tauEnabled t v :=
      m.tauEnabled_congr t s v hv_rphase hv_rdata hv_rnat htStep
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
            h2en
        · apply Prod.ext
          · funext i
            change (if m.writesPhase (m.tauAct t) i = true then
                (m.tauPhaseExpr t i).eval (fun cid => m.tauCond t cid
                  (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                  (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                  (maskNat (m.readsNat (m.tauAct t)) v.2.2))
              else v.1 i) =
              (if m.writesPhase (m.tauAct ⟨a.val, hlt⟩) i = true then
                (m.tauPhaseExpr ⟨a.val, hlt⟩ i).eval (fun cid => m.tauCond ⟨a.val, hlt⟩ cid
                  (m.maskPhase (m.readsPhase (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).1)
                  (m.maskData (m.readsData (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.1)
                  (maskNat (m.readsNat (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2))
              else (m.tauApply t s).1 i)
            rw [hta2_eq, hu_mp, hu_md, hu_mn, hv_mp, hv_md, hv_mn]
            by_cases hwt : m.writesPhase (m.tauAct t) i = true
            · have hwa : m.writesPhase a i = false := hP_ww i hwt
              simp [hwt, hwa, tauApply]
            · have hwtf : m.writesPhase (m.tauAct t) i = false := Bool.eq_false_iff.mpr hwt
              rw [hv_def]
              simp only [hwtf, Bool.false_eq_true, ite_false, tauApply, hta2_eq]
          · apply Prod.ext
            · funext j
              change (if m.writesData (m.tauAct t) j = true then
                  m.tauData t
                    (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                    (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                    (maskNat (m.readsNat (m.tauAct t)) v.2.2) j
                else v.2.1 j) =
                (if m.writesData (m.tauAct ⟨a.val, hlt⟩) j = true then
                  m.tauData ⟨a.val, hlt⟩
                    (m.maskPhase (m.readsPhase (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).1)
                    (m.maskData (m.readsData (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.1)
                    (maskNat (m.readsNat (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2) j
                else (m.tauApply t s).2.1 j)
              rw [hta2_eq, hu_mp, hu_md, hu_mn, hv_mp, hv_md, hv_mn]
              by_cases hwt : m.writesData (m.tauAct t) j = true
              · have hwa : m.writesData a j = false := hD_ww j hwt
                simp [hwt, hwa, tauApply]
              · have hwtf : m.writesData (m.tauAct t) j = false := Bool.eq_false_iff.mpr hwt
                rw [hv_def]
                simp only [hwtf, Bool.false_eq_true, ite_false, tauApply, hta2_eq]
            · funext k
              change (if m.writesNat (m.tauAct t) k = true then
                  match m.tauNatOp t k with
                  | .keep => v.2.2 k
                  | .dec d => maskNat (m.readsNat (m.tauAct t)) v.2.2 k - d
                  | .inc d => maskNat (m.readsNat (m.tauAct t)) v.2.2 k + d
                  | .other => m.tauNatOther t
                    (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                    (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                    (maskNat (m.readsNat (m.tauAct t)) v.2.2) k
                else v.2.2 k) =
                (if m.writesNat (m.tauAct ⟨a.val, hlt⟩) k = true then
                  match m.tauNatOp ⟨a.val, hlt⟩ k with
                  | .keep => (m.tauApply t s).2.2 k
                  | .dec d => maskNat (m.readsNat (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2 k - d
                  | .inc d => maskNat (m.readsNat (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2 k + d
                  | .other => m.tauNatOther ⟨a.val, hlt⟩
                    (m.maskPhase (m.readsPhase (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).1)
                    (m.maskData (m.readsData (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.1)
                    (maskNat (m.readsNat (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2) k
                else (m.tauApply t s).2.2 k)
              rw [hta2_eq, hu_mp, hu_md, hu_mn, hv_mp, hv_md, hv_mn]
              by_cases hwt : m.writesNat (m.tauAct t) k = true
              · have hwa : m.writesNat a k = false := hN_ww k hwt
                have hvk : v.2.2 k = s.2.2 k := hv_eq_nat k hwa
                simp [hwt, hwa, hvk, tauApply]
              · have hwtf : m.writesNat (m.tauAct t) k = false := Bool.eq_false_iff.mpr hwt
                rw [hv_def]
                simp only [hwtf, Bool.false_eq_true, ite_false, tauApply, hta2_eq]
      · rename_i h'
        exact False.elim (h' hlt)
    · rename_i hnlt
      split
      · rename_i h'
        exact False.elim (hnlt h')
      · obtain ⟨w, hpgA, hguardA, hv_def⟩ := haStep
        refine ⟨w, ?_, ?_, ?_⟩
        · intro i ph hgp
          have hr : m.readsPhase a i = true := by
            have := finAll_eq_true (finAll_eq_true m.guardReadsOk a) i
            simpa [hgp] using this
          have hnw : m.writesPhase (m.tauAct t) i = false := by
            cases h : m.writesPhase (m.tauAct t) i
            · rfl
            · exfalso; have := hP_wr i h; rw [hr] at this; cases this
          simp only [tauApply, hnw, Bool.false_eq_true, ite_false]
          exact hpgA i ph hgp
        · rw [hu_mp, hu_md, hu_mn]
          exact hguardA
        · apply Prod.ext
          · funext i
            change (if m.writesPhase (m.tauAct t) i = true then
                (m.tauPhaseExpr t i).eval (fun cid => m.tauCond t cid
                  (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                  (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                  (maskNat (m.readsNat (m.tauAct t)) v.2.2))
              else v.1 i) =
              (if m.writesPhase a i = true then
                m.actPhase a w
                  (m.maskPhase (m.readsPhase a) (m.tauApply t s).1)
                  (m.maskData (m.readsData a) (m.tauApply t s).2.1)
                  (maskNat (m.readsNat a) (m.tauApply t s).2.2) i
              else (m.tauApply t s).1 i)
            rw [hu_mp, hu_md, hu_mn, hv_mp, hv_md, hv_mn]
            by_cases hwt : m.writesPhase (m.tauAct t) i = true
            · have hwa : m.writesPhase a i = false := hP_ww i hwt
              simp [hwt, hwa, tauApply]
            · have hwtf : m.writesPhase (m.tauAct t) i = false := Bool.eq_false_iff.mpr hwt
              rw [hv_def]
              simp [hwtf, tauApply]
          · apply Prod.ext
            · funext j
              change (if m.writesData (m.tauAct t) j = true then
                  m.tauData t
                    (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                    (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                    (maskNat (m.readsNat (m.tauAct t)) v.2.2) j
                else v.2.1 j) =
                (if m.writesData a j = true then
                  m.actData a w
                    (m.maskPhase (m.readsPhase a) (m.tauApply t s).1)
                    (m.maskData (m.readsData a) (m.tauApply t s).2.1)
                    (maskNat (m.readsNat a) (m.tauApply t s).2.2) j
                else (m.tauApply t s).2.1 j)
              rw [hu_mp, hu_md, hu_mn, hv_mp, hv_md, hv_mn]
              by_cases hwt : m.writesData (m.tauAct t) j = true
              · have hwa : m.writesData a j = false := hD_ww j hwt
                simp [hwt, hwa, tauApply]
              · have hwtf : m.writesData (m.tauAct t) j = false := Bool.eq_false_iff.mpr hwt
                rw [hv_def]
                simp [hwtf, tauApply]
            · funext k
              change (if m.writesNat (m.tauAct t) k = true then
                  match m.tauNatOp t k with
                  | .keep => v.2.2 k
                  | .dec d => maskNat (m.readsNat (m.tauAct t)) v.2.2 k - d
                  | .inc d => maskNat (m.readsNat (m.tauAct t)) v.2.2 k + d
                  | .other => m.tauNatOther t
                    (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                    (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                    (maskNat (m.readsNat (m.tauAct t)) v.2.2) k
                else v.2.2 k) =
                (if m.writesNat a k = true then
                  m.actNat a w
                    (m.maskPhase (m.readsPhase a) (m.tauApply t s).1)
                    (m.maskData (m.readsData a) (m.tauApply t s).2.1)
                    (maskNat (m.readsNat a) (m.tauApply t s).2.2) k
                else (m.tauApply t s).2.2 k)
              rw [hu_mp, hu_md, hu_mn, hv_mp, hv_md, hv_mn]
              by_cases hwt : m.writesNat (m.tauAct t) k = true
              · have hwa : m.writesNat a k = false := hN_ww k hwt
                have hvk : v.2.2 k = s.2.2 k := hv_eq_nat k hwa
                simp [hwt, hwa, hvk, tauApply]
              · have hwtf : m.writesNat (m.tauAct t) k = false := Bool.eq_false_iff.mpr hwt
                rw [hv_def]
                simp [hwtf, tauApply]

theorem certificate : ConfluenceCert m.concrete m.tauAll m.tauPrio m.measure :=
  ⟨m.tauPrio_sub_aux, m.tau_sub_aux, m.tau_det_aux, m.tau_wf_aux, m.diamond_aux, m.tau_safe_bwd_aux⟩

theorem optimization_correct :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ s, Reachable m.reduced s → m.reduced.safe s) :=
  confluence_safety_iff m.certificate

theorem specification_correct :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ s, Reachable (withStuttering m.reduced) s → m.reduced.safe s) :=
  confluence_specification_iff m.certificate

theorem counterexample_lifts {s : State V PCount PhaseCount DCount NCount}
    (hr : Reachable m.reduced s) (bad : ¬ m.reduced.safe s) :
    Reachable m.concrete s ∧ ¬ m.concrete.safe s :=
  confluence_counterexample_lifts m.certificate hr bad

theorem deadlock_preserved :
    (∃ s, Reachable m.concrete s ∧ ¬ ∃ t, m.concrete.next s t) ↔
    (∃ s, Reachable m.reduced s ∧ ¬ ∃ t, m.reduced.next s t) :=
  confluence_deadlock_iff m.certificate

end SlotModel
end
end TlxOptimization.ConfluenceRule

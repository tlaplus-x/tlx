/- Well-founded tau-confluence action prioritization for unconstrained and
   constrained safety (`System State` and `ConstrainedSystem State`).
   Proves safety, stuttering safety, counterexample lifting, and deadlock
   preservation over composite lexicographic natural measures (finite phase
   ranks, bounded natural counters, and finite-set cardinalities) without
   assuming diamond, termination, or observation-preservation obligations as
   premises. -/
set_option autoImplicit false

/- Cardinality and finite-set erasure/construction laws extending the shared
   `TlxOptimization.FinSet` carrier from `FinSet.lean` (using only `propext`,
   `Classical.choice`, and `Quot.sound`). -/
namespace TlxOptimization.FinSet
noncomputable section

def card {α : Type} (s : FinSet α) : Nat :=
  Quotient.liftOn s (fun l =>
    letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
    (dedupList l).length) (fun l1 l2 h => by
    letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
    exact nodup_length_eq (nodup_dedupList l1) (nodup_dedupList l2) (fun x => by
      rw [mem_dedupList, mem_dedupList]; exact h x))

def erase {α : Type} (x : α) (s : FinSet α) : FinSet α :=
  letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
  Quotient.liftOn s (fun l => ofList (l.filter (fun y => decide (y ≠ x)))) (fun l1 l2 h =>
    Quotient.sound (fun y => by simp only [List.mem_filter, h y]))

theorem card_empty {α : Type} : card (empty : FinSet α) = 0 := rfl

theorem card_erase_lt {α : Type} {x : α} {s : FinSet α} (hx : x ∈ s) :
    card (erase x s) < card s := by
  letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
  induction s using Quotient.ind with
  | _ l =>
    change (dedupList (l.filter (fun y => decide (y ≠ x)))).length < (dedupList l).length
    have hx_d : x ∈ dedupList l := mem_dedupList.mpr hx
    have hnd_e : ((dedupList l).erase x).Nodup := (nodup_dedupList l).erase x
    have heqv : ∀ y, y ∈ dedupList (l.filter (fun z => decide (z ≠ x))) ↔ y ∈ (dedupList l).erase x := by
      intro y
      rw [mem_dedupList, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨hy, hne⟩
        exact (List.mem_erase_of_ne hne).mpr (mem_dedupList.mpr hy)
      · intro hy
        have hne : y ≠ x := fun h => (List.Nodup.not_mem_erase (nodup_dedupList l)) (h ▸ hy)
        exact ⟨mem_dedupList.mp (List.mem_of_mem_erase hy), hne⟩
    have hlen_eq : (dedupList (l.filter (fun z => decide (z ≠ x)))).length = ((dedupList l).erase x).length :=
      nodup_length_eq (nodup_dedupList _) hnd_e heqv
    have hpos : 0 < (dedupList l).length := List.length_pos_of_mem hx_d
    rw [hlen_eq, List.length_erase_of_mem hx_d]
    omega

theorem card_erase_le {α : Type} {x : α} {s : FinSet α} :
    card (erase x s) ≤ card s := by
  by_cases hx : x ∈ s
  · exact Nat.le_of_lt (card_erase_lt hx)
  · letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
    induction s using Quotient.ind with
    | _ l =>
      change (dedupList (l.filter (fun y => decide (y ≠ x)))).length ≤ (dedupList l).length
      have hnot : x ∉ l := hx
      have heqv : ∀ y, y ∈ dedupList (l.filter (fun z => decide (z ≠ x))) ↔ y ∈ dedupList l := by
        intro y
        rw [mem_dedupList, mem_dedupList, List.mem_filter, decide_eq_true_eq]
        constructor
        · exact fun h => h.1
        · intro hy; exact ⟨hy, fun h => hnot (h ▸ hy)⟩
      exact Nat.le_of_eq (nodup_length_eq (nodup_dedupList _) (nodup_dedupList _) heqv)

theorem card_insert_eq {α : Type} {x : α} {s : FinSet α} (hx : x ∉ s) :
    card (insert x s) = card s + 1 := by
  letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
  induction s using Quotient.ind with
  | _ l =>
    change (dedupList (x :: l)).length = (dedupList l).length + 1
    have hnot : x ∉ l := hx
    simp [dedupList, hnot]

theorem card_le_insert {α : Type} {x : α} {s : FinSet α} :
    card s ≤ card (insert x s) := by
  by_cases hx : x ∈ s
  · letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
    induction s using Quotient.ind with
    | _ l =>
      change (dedupList l).length ≤ (dedupList (x :: l)).length
      have hmem : x ∈ l := hx
      simp [dedupList, hmem]
  · rw [card_insert_eq hx]
    omega

def ofFn {α : Type} {k : Nat} (f : Fin k → α) : FinSet α :=
  ofList ((List.finRange k).map f)

theorem card_ofFn_le {α : Type} {k : Nat} (f : Fin k → α) : card (ofFn f) ≤ k := by
  letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
  change (dedupList ((List.finRange k).map f)).length ≤ k
  have h1 := dedupList_length_le ((List.finRange k).map f)
  simp only [List.length_map, List.length_finRange] at h1
  exact h1

end
end TlxOptimization.FinSet

namespace TlxOptimization.ConfluenceRule
open TlxOptimization
noncomputable section

/-- Lexicographic tuple of `n` natural numbers (index `0` is most significant). -/
inductive LexTuple : Nat → Type where
  | nil : LexTuple 0
  | cons {n : Nat} : Nat → LexTuple n → LexTuple (n + 1)

namespace LexTuple

def ofFn : {n : Nat} → (Fin n → Nat) → LexTuple n
  | 0, _ => .nil
  | _ + 1, f => .cons (f ⟨0, Nat.zero_lt_succ _⟩) (ofFn (fun i => f i.succ))

def lt : {n : Nat} → LexTuple n → LexTuple n → Prop
  | 0, .nil, .nil => False
  | _ + 1, .cons a as, .cons b bs => a < b ∨ (a = b ∧ lt as bs)

private theorem acc_cons {n : Nat} (hwf : WellFounded (lt (n := n))) :
    ∀ a : Nat, ∀ as : LexTuple n, Acc (lt (n := n + 1)) (.cons a as) := by
  intro a
  refine Nat.strongRecOn a ?_
  intro k ih_k as
  refine hwf.induction (C := fun xs => Acc (lt (n := n + 1)) (.cons k xs)) as ?_
  intro xs ih_xs
  refine Acc.intro _ ?_
  intro y hy
  cases y with
  | cons b bs =>
    rcases hy with hlt | ⟨rfl, htail⟩
    · exact ih_k b hlt bs
    · exact ih_xs bs htail

theorem wf : ∀ n : Nat, WellFounded (lt (n := n))
  | 0 => ⟨fun x => by cases x; exact Acc.intro _ (fun y hy => by cases y; exact False.elim hy)⟩
  | n + 1 => ⟨fun x => by cases x with | cons a as => exact acc_cons (wf n) a as⟩

theorem lt_of_le_lt : {n : Nat} → {f g : Fin n → Nat} → {r : Fin n} →
    (∀ i : Fin n, i.val < r.val → f i ≤ g i) →
    f r < g r →
    lt (ofFn f) (ofFn g)
  | 0, _, _, r, _, _ => r.elim0
  | _ + 1, f, g, r, hle, hlt => by
    cases r using Fin.cases with
    | zero =>
      exact Or.inl hlt
    | succ r' =>
      have h0 : f ⟨0, Nat.zero_lt_succ _⟩ ≤ g ⟨0, Nat.zero_lt_succ _⟩ :=
        hle ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_lt_succ r'.val)
      rcases Nat.lt_or_eq_of_le h0 with hlt0 | heq0
      · exact Or.inl hlt0
      · refine Or.inr ⟨heq0, lt_of_le_lt (f := fun i => f i.succ) (g := fun i => g i.succ) (r := r') ?_ hlt⟩
        intro i hi
        exact hle i.succ (Nat.succ_lt_succ hi)

end LexTuple

/-- Reduced transition relation: when any prioritized tau step is enabled at `s`,
    explore only `tauPrio s`; otherwise explore the original `next s`. -/
def nextRed {S : Type} (next tauPrio : S → S → Prop) (s t : S) : Prop :=
  @_root_.ite Prop (∃ u, tauPrio s u) (Classical.propDecidable _) (tauPrio s t) (next s t)

/-- Unconstrained transition system obtained by prioritizing `tauPrio` over `m.next`. -/
def reduced {S : Type} (m : System S) (tauPrio : S → S → Prop) : System S where
  initial := m.initial
  next := nextRed m.next tauPrio
  safe := m.safe

/-- Constrained transition system obtained by prioritizing `tauPrio` over `m.next`. -/
def reducedConstrained {S : Type} (m : ConstrainedSystem S) (tauPrio : S → S → Prop) : ConstrainedSystem S where
  initial := m.initial
  next := nextRed m.next tauPrio
  safe := m.safe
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

/-- Well-founded tau-confluence certificate over `System S` with well-founded
    measure `(M, lt)`. `tauAll` is the union of certified confluent internal
    actions; `tauPrio` is a deterministic prioritized selector within `tauAll`. -/
structure ConfluenceCert {S M : Type}
    (m : System S) (tauAll tauPrio : S → S → Prop)
    (lt : M → M → Prop) (measure : S → M) : Prop where
  wf : WellFounded lt
  tauPrio_sub : ∀ s u, tauPrio s u → tauAll s u
  tau_sub : ∀ s u, tauAll s u → m.next s u
  tau_det : ∀ s u₁ u₂, tauPrio s u₁ → tauPrio s u₂ → u₁ = u₂
  tau_wf : ∀ s u, tauAll s u → lt (measure u) (measure s)
  diamond : ∀ s u t, tauAll s u → m.next s t → (t = u) ∨ (∃ w, m.next u w ∧ tauAll t w)
  tau_safe_bwd : ∀ s u, tauAll s u → m.safe u → m.safe s

theorem nextRed_sub {S M : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {lt : M → M → Prop} {measure : S → M}
    (c : ConfluenceCert m tauAll tauPrio lt measure) {s t : S}
    (h : nextRed m.next tauPrio s t) : m.next s t := by
  dsimp only [nextRed] at h
  split at h
  · exact c.tau_sub s t (c.tauPrio_sub s t h)
  · exact h

theorem tauStar_exists_nf {S M : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {lt : M → M → Prop} {measure : S → M}
    (c : ConfluenceCert m tauAll tauPrio lt measure) (s : S) :
    ∃ s', TauStar tauPrio s s' ∧ ¬ ∃ u, tauPrio s' u := by
  suffices h : ∀ x : M, ∀ s : S, measure s = x → ∃ s', TauStar tauPrio s s' ∧ ¬ ∃ u, tauPrio s' u from
    h (measure s) s rfl
  intro x
  refine c.wf.induction (C := fun x => ∀ s : S, measure s = x → ∃ s', TauStar tauPrio s s' ∧ ¬ ∃ u, tauPrio s' u) x ?_
  intro k ih s hms
  by_cases hen : ∃ u, tauPrio s u
  · obtain ⟨u, hsu⟩ := hen
    have hlt : lt (measure u) k := hms ▸ c.tau_wf s u (c.tauPrio_sub s u hsu)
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

theorem tauStar_diamond {S M : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {lt : M → M → Prop} {measure : S → M}
    (c : ConfluenceCert m tauAll tauPrio lt measure) {s s' : S}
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

theorem reachable_red_sub {S M : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {lt : M → M → Prop} {measure : S → M}
    (c : ConfluenceCert m tauAll tauPrio lt measure) {s : S}
    (hr : Reachable (reduced m tauPrio) s) : Reachable m s := by
  induction hr with
  | initial hi => exact .initial hi
  | @step x y _ hxy ih => exact .step ih (nextRed_sub c hxy)

theorem reachable_to_red {S M : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {lt : M → M → Prop} {measure : S → M}
    (c : ConfluenceCert m tauAll tauPrio lt measure) {s : S}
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

theorem tauStar_safe_bwd {S M : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {lt : M → M → Prop} {measure : S → M}
    (c : ConfluenceCert m tauAll tauPrio lt measure) {s s' : S}
    (ht : TauStar tauAll s s') (hs' : m.safe s') : m.safe s := by
  induction ht with
  | refl => exact hs'
  | step hxy _ ih => exact c.tau_safe_bwd _ _ hxy (ih hs')

theorem confluence_safety_iff {S M : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {lt : M → M → Prop} {measure : S → M}
    (c : ConfluenceCert m tauAll tauPrio lt measure) :
    (∀ s, Reachable m s → m.safe s) ↔
    (∀ s, Reachable (reduced m tauPrio) s → (reduced m tauPrio).safe s) := by
  constructor
  · intro hm s hr
    exact hm s (reachable_red_sub c hr)
  · intro hr s hm
    obtain ⟨s', hss', hrs'⟩ := reachable_to_red c hm
    exact tauStar_safe_bwd c hss' (hr s' hrs')

theorem confluence_specification_iff {S M : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {lt : M → M → Prop} {measure : S → M}
    (c : ConfluenceCert m tauAll tauPrio lt measure) :
    (∀ s, Reachable (withStuttering m) s → m.safe s) ↔
    (∀ s, Reachable (withStuttering (reduced m tauPrio)) s → (reduced m tauPrio).safe s) := by
  simpa only [stuttering_reachable_iff] using confluence_safety_iff c

theorem confluence_counterexample_lifts {S M : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {lt : M → M → Prop} {measure : S → M}
    (c : ConfluenceCert m tauAll tauPrio lt measure) {s : S}
    (hr : Reachable (reduced m tauPrio) s) (bad : ¬ (reduced m tauPrio).safe s) :
    Reachable m s ∧ ¬ m.safe s :=
  ⟨reachable_red_sub c hr, bad⟩

theorem confluence_deadlock_iff {S M : Type} {m : System S} {tauAll tauPrio : S → S → Prop}
    {lt : M → M → Prop} {measure : S → M}
    (c : ConfluenceCert m tauAll tauPrio lt measure) :
    (∃ s, Reachable m s ∧ ¬ ∃ t, m.next s t) ↔
    (∃ s, Reachable (reduced m tauPrio) s ∧ ¬ ∃ t, (reduced m tauPrio).next s t) := by
  constructor
  · rintro ⟨s, hs, hno⟩
    obtain ⟨s', hss', hrs'⟩ := reachable_to_red c hs
    cases hss' with
    | refl =>
      exact ⟨s, hrs', fun ⟨t, ht⟩ => hno ⟨t, nextRed_sub c ht⟩⟩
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

theorem const_subst_confluence_certificate {S M V : Type} {k : Nat}
    (sys : (Fin k → V) → System S) (tauAll tauPrio : S → S → Prop)
    (lt : M → M → Prop) (measure : S → M)
    (constVals targetVals : Fin k → V)
    (hSubst : ∀ i : Fin k, constVals i = targetVals i)
    (cert : ConfluenceCert (sys targetVals) tauAll tauPrio lt measure) :
    ConfluenceCert (sys constVals) tauAll tauPrio lt measure := by
  have hEq : constVals = targetVals := funext hSubst
  rw [hEq]
  exact cert

/- ---------------------------------------------------------------------------
   Constrained well-founded tau-confluence over `ConstrainedSystem State`.
   Reuses `ConfluenceCert` for base well-foundedness, diamond, and safety.
   --------------------------------------------------------------------------- -/

structure ConstrainedConfluenceCert {S M : Type}
    (m : ConstrainedSystem S) (tauAll tauPrio : S → S → Prop)
    (lt : M → M → Prop) (measure : S → M) : Prop where
  base : ConfluenceCert m.toSystem tauAll tauPrio lt measure
  tau_constraint_fwd : ∀ s u, tauAll s u → m.constraint s → m.constraint u
  tau_action_constraint : ∀ s u, tauAll s u → m.actionConstraint s u
  diamond_action_constraint : ∀ s u t w,
    tauAll s u → m.next s t → m.next u w → tauAll t w →
    m.actionConstraint s t → m.actionConstraint u w
  tau_action_safe : ∀ s u, tauAll s u → m.actionSafe s u
  diamond_action_safe_bwd : ∀ s u t w,
    tauAll s u → m.next s t → m.next u w → tauAll t w →
    m.actionSafe u w → m.actionSafe s t

theorem admitted_constraint {S : Type} {m : ConstrainedSystem S} {s : S}
    (h : AdmittedReachable m s) : m.constraint s := by
  cases h with
  | initial _ hc => exact hc
  | step _ _ hc _ => exact hc

theorem admitted_reachable_safe {S : Type} {m : ConstrainedSystem S}
    (hsafe : ConstrainedSafe m) {s : S} (hr : AdmittedReachable m s) : m.safe s := by
  cases hr with
  | initial hi _ => exact (hsafe.1 s hi).1
  | step hx hxy _ _ => exact (hsafe.2 _ s hx hxy).1

theorem tauStar_constraint_fwd {S M : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {lt : M → M → Prop} {measure : S → M}
    (c : ConstrainedConfluenceCert m tauAll tauPrio lt measure) {s s' : S}
    (ht : TauStar tauAll s s') (hc : m.constraint s) : m.constraint s' := by
  induction ht with
  | refl => exact hc
  | step hxy _ ih => exact ih (c.tau_constraint_fwd _ _ hxy hc)

theorem tauStar_admitted_reachable_red {S M : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {lt : M → M → Prop} {measure : S → M}
    (c : ConstrainedConfluenceCert m tauAll tauPrio lt measure) {s s' : S}
    (hr : AdmittedReachable (reducedConstrained m tauPrio) s) (ht : TauStar tauPrio s s') :
    AdmittedReachable (reducedConstrained m tauPrio) s' := by
  induction ht with
  | refl => exact hr
  | @step x y _ hxy _ ih =>
    have hcx : m.constraint x := admitted_constraint (m := reducedConstrained m tauPrio) hr
    have htau : tauAll x y := c.base.tauPrio_sub x y hxy
    have hstep : (reducedConstrained m tauPrio).next x y := by
      dsimp only [reducedConstrained, nextRed]
      have hen : ∃ u, tauPrio x u := ⟨y, hxy⟩
      simp [hen, hxy]
    exact ih (.step hr hstep (c.tau_constraint_fwd x y htau hcx) (c.tau_action_constraint x y htau))

theorem tauStar_diamond_constrained {S M : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {lt : M → M → Prop} {measure : S → M}
    (c : ConstrainedConfluenceCert m tauAll tauPrio lt measure) {s s' : S}
    (ht : TauStar tauAll s s') :
    ∀ {t : S}, m.next s t →
      ∃ t', TauStar tauAll t t' ∧
        ((s' = t' ∧ m.actionSafe s t) ∨
         (m.next s' t' ∧
          (m.actionConstraint s t → m.actionConstraint s' t') ∧
          (m.actionSafe s' t' → m.actionSafe s t))) := by
  induction ht with
  | refl =>
    intro t hst
    exact ⟨t, .refl, Or.inr ⟨hst, id, id⟩⟩
  | @step x u y hxu huy ih =>
    intro t hxt
    rcases c.base.diamond x u t hxu hxt with rfl | ⟨w, huw, htw⟩
    · exact ⟨y, huy, Or.inl ⟨rfl, c.tau_action_safe x t hxu⟩⟩
    · obtain ⟨t', hwt', hrel⟩ := ih huw
      rcases hrel with ⟨rfl, hsafe_uw⟩ | ⟨hnext_yt', hac_imp, hsafe_imp⟩
      · exact ⟨y, .step htw hwt', Or.inl ⟨rfl, c.diamond_action_safe_bwd x u t w hxu hxt huw htw hsafe_uw⟩⟩
      · refine ⟨t', .step htw hwt', Or.inr ⟨hnext_yt', ?_, ?_⟩⟩
        · intro hac_xt
          exact hac_imp (c.diamond_action_constraint x u t w hxu hxt huw htw hac_xt)
        · intro hsafe_yt'
          exact c.diamond_action_safe_bwd x u t w hxu hxt huw htw (hsafe_imp hsafe_yt')

theorem admitted_reachable_red_sub {S M : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {lt : M → M → Prop} {measure : S → M}
    (c : ConstrainedConfluenceCert m tauAll tauPrio lt measure) {s : S}
    (hr : AdmittedReachable (reducedConstrained m tauPrio) s) : AdmittedReachable m s := by
  induction hr with
  | initial hi hc => exact .initial hi hc
  | @step x y _ hxy hcy hacy ih => exact .step ih (nextRed_sub c.base hxy) hcy hacy

theorem admitted_reachable_to_red {S M : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {lt : M → M → Prop} {measure : S → M}
    (c : ConstrainedConfluenceCert m tauAll tauPrio lt measure) {s : S}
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
    rcases hrel with ⟨rfl, _⟩ | ⟨hstep, hac_imp, _⟩
    · exact ⟨s₂, hyt', hr2⟩
    · have hred : (reducedConstrained m tauPrio).next s₂ t' := by
        dsimp only [reducedConstrained, nextRed]
        simp [hnf2, hstep]
      have hct' : m.constraint t' := tauStar_constraint_fwd c hyt' hcy
      exact ⟨t', hyt', .step hr2 hred hct' (hac_imp hacxy)⟩

theorem constrained_confluence_safety_iff {S M : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {lt : M → M → Prop} {measure : S → M}
    (c : ConstrainedConfluenceCert m tauAll tauPrio lt measure) :
    ConstrainedSafe m ↔ ConstrainedSafe (reducedConstrained m tauPrio) := by
  constructor
  · rintro ⟨hbInit, hbStep⟩
    refine ⟨fun s hs => hbInit s hs, fun s t hrs hred => ?_⟩
    exact hbStep s t (admitted_reachable_red_sub c hrs) (nextRed_sub c.base hred)
  · rintro ⟨haInit, haStep⟩
    refine ⟨fun s hs => haInit s hs, fun s t hs hst => ?_⟩
    obtain ⟨s₁, hss1, hr1⟩ := admitted_reachable_to_red c hs
    obtain ⟨s₂, hs12, hnf2⟩ := tauStar_exists_nf c.base s₁
    have hss2 : TauStar tauAll s s₂ := tauStar_trans hss1 (tauStar_mono c.base.tauPrio_sub hs12)
    have hr2 : AdmittedReachable (reducedConstrained m tauPrio) s₂ := tauStar_admitted_reachable_red c hr1 hs12
    obtain ⟨t', htt', hrel⟩ := tauStar_diamond_constrained c hss2 hst
    rcases hrel with ⟨rfl, hactSafe⟩ | ⟨hstep, _, hactSafeImp⟩
    · have hsafe_s2 : m.safe s₂ := admitted_reachable_safe ⟨haInit, haStep⟩ hr2
      exact ⟨tauStar_safe_bwd c.base htt' hsafe_s2, hactSafe⟩
    · have hred : (reducedConstrained m tauPrio).next s₂ t' := by
        dsimp only [reducedConstrained, nextRed]
        simp [hnf2, hstep]
      have ⟨hsafe_t', hact_s2t'⟩ := haStep s₂ t' hr2 hred
      exact ⟨tauStar_safe_bwd c.base htt' hsafe_t', hactSafeImp hact_s2t'⟩

theorem constrained_confluence_init_counterexample_lifts {S M : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {lt : M → M → Prop} {measure : S → M}
    (_c : ConstrainedConfluenceCert m tauAll tauPrio lt measure) {s : S}
    (hi : (reducedConstrained m tauPrio).initial s)
    (bad : ¬ ((reducedConstrained m tauPrio).safe s ∧ (reducedConstrained m tauPrio).initSafe s)) :
    m.initial s ∧ ¬ (m.safe s ∧ m.initSafe s) :=
  ⟨hi, bad⟩

theorem constrained_confluence_step_counterexample_lifts {S M : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {lt : M → M → Prop} {measure : S → M}
    (c : ConstrainedConfluenceCert m tauAll tauPrio lt measure) {s t : S}
    (hs : AdmittedReachable (reducedConstrained m tauPrio) s)
    (hst : (reducedConstrained m tauPrio).next s t)
    (bad : ¬ ((reducedConstrained m tauPrio).safe t ∧ (reducedConstrained m tauPrio).actionSafe s t)) :
    AdmittedReachable m s ∧ m.next s t ∧ ¬ (m.safe t ∧ m.actionSafe s t) :=
  ⟨admitted_reachable_red_sub c hs, nextRed_sub c.base hst, bad⟩

theorem constrained_confluence_deadlock_iff {S M : Type} {m : ConstrainedSystem S}
    {tauAll tauPrio : S → S → Prop} {lt : M → M → Prop} {measure : S → M}
    (c : ConstrainedConfluenceCert m tauAll tauPrio lt measure) :
    (∃ s, AdmittedReachable m s ∧ ¬ ∃ t, m.next s t) ↔
    (∃ s, AdmittedReachable (reducedConstrained m tauPrio) s ∧ ¬ ∃ t, (reducedConstrained m tauPrio).next s t) := by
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
      dsimp only [reducedConstrained, nextRed]
      have hen : ∃ v, tauPrio s v := ⟨u, hsu⟩
      simp [hen, hsu]
    refine ⟨s, admitted_reachable_red_sub c hrs, fun ⟨t, ht⟩ => ?_⟩
    apply hno
    refine ⟨t, ?_⟩
    dsimp only [reducedConstrained, nextRed]
    simp [hnotau, ht]

theorem const_subst_constrained_confluence_certificate {S M V : Type} {k : Nat}
    (sys : (Fin k → V) → ConstrainedSystem S) (tauAll tauPrio : S → S → Prop)
    (lt : M → M → Prop) (measure : S → M)
    (constVals targetVals : Fin k → V)
    (hSubst : ∀ i : Fin k, constVals i = targetVals i)
    (cert : ConstrainedConfluenceCert (sys targetVals) tauAll tauPrio lt measure) :
    ConstrainedConfluenceCert (sys constVals) tauAll tauPrio lt measure := by
  have hEq : constVals = targetVals := funext hSubst
  rw [hEq]
  exact cert

/- ---------------------------------------------------------------------------
   Slot-based disjunctive action model (`SlotModel`).
   Connects lowered phase slots, opaque data slots, natural counter slots,
   and finite-set slots to both `ConfluenceCert` and `ConstrainedConfluenceCert`
   using kernel-checked (`decide`) finite read/write, mutual-exclusion,
   composite lexicographic measure-decrease, and observation/constraint/action
   preservation tables.
   --------------------------------------------------------------------------- -/

abbrev State (V : Type) (PCount PhaseCount DCount NCount SCount : Nat) :=
  (Fin PCount → Fin PhaseCount) × (Fin DCount → V) × (Fin NCount → Nat) × (Fin SCount → FinSet V)

abbrev View (V : Type) (PCount DCount NCount SCount : Nat) :=
  (Fin PCount → Nat) × (Fin DCount → V) × (Fin NCount → Nat) × (Fin SCount → FinSet V)

inductive PhaseExpr (PhaseCount : Nat) where
  | const (ph : Fin PhaseCount)
  | ite (condId : Nat) (yes no : PhaseExpr PhaseCount)

def PhaseExpr.eval {PhaseCount : Nat} (cond : Nat → Prop) : PhaseExpr PhaseCount → Fin PhaseCount
  | .const ph => ph
  | .ite cid yes no =>
    @_root_.ite (Fin PhaseCount) (cond cid) (Classical.propDecidable _) (yes.eval cond) (no.eval cond)

def PhaseExpr.allTargets {PhaseCount : Nat} (P : Fin PhaseCount → Bool) : PhaseExpr PhaseCount → Bool
  | .const ph => P ph
  | .ite _ yes no => yes.allTargets P && no.allTargets P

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
  | setConst (val : Nat)
  | other
  deriving DecidableEq

inductive TauSetOp where
  | keep
  | erase
  | clear
  | insert
  | constCard (card : Nat)
  | other
  deriving DecidableEq

/-- Interval guard `[lo, hi)` on a `Nat` slot or `FinSet.card` (`hi = none` means unbounded above). -/
structure NatRange where
  lo : Nat
  hi : Option Nat
  deriving DecidableEq

def NatRange.any : NatRange := ⟨0, none⟩

def NatRange.isConstrained (r : NatRange) : Bool :=
  decide (0 < r.lo) || r.hi.isSome

def NatRange.holds (r : NatRange) (n : Nat) : Prop :=
  r.lo ≤ n ∧ match r.hi with
    | none => True
    | some b => n < b

def NatRange.mutex (r1 r2 : NatRange) : Bool :=
  (match r1.hi with | some b1 => decide (b1 ≤ r2.lo) | none => false) ||
  (match r2.hi with | some b2 => decide (b2 ≤ r1.lo) | none => false)

theorem NatRange.not_both {r1 r2 : NatRange} {n : Nat}
    (hm : NatRange.mutex r1 r2 = true) (h1 : r1.holds n) (h2 : r2.holds n) : False := by
  unfold NatRange.mutex at hm
  unfold NatRange.holds at h1 h2
  simp only [Bool.or_eq_true] at hm
  rcases hm with hm1 | hm2
  · cases hb1 : r1.hi with
    | none => simp [hb1] at hm1
    | some b1 =>
      simp only [hb1, decide_eq_true_eq] at hm1 h1
      omega
  · cases hb2 : r2.hi with
    | none => simp [hb2] at hm2
    | some b2 =>
      simp only [hb2, decide_eq_true_eq] at hm2 h2
      omega

def foldlAdd {α : Type} (f : α → Nat) (xs : List α) : Nat :=
  xs.foldl (fun acc x => acc + f x) 0

private theorem foldlAdd_shift {α : Type} (f : α → Nat) (xs : List α) (base : Nat) :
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

def maskSet {V : Type} {SCount : Nat} (mask : Fin SCount → Bool) (s : Fin SCount → FinSet V) : Fin SCount → FinSet V :=
  fun c => if mask c then s c else FinSet.empty

/-- Shared decidable preservation check for any observation/constraint/action view. -/
def viewPreservedCheck {PCount PhaseCount DCount NCount SCount ActCount TauCount : Nat}
    (tauLe : TauCount ≤ ActCount)
    (defaultPhase : Fin PhaseCount)
    (writesPhase : Fin ActCount → Fin PCount → Bool)
    (writesData : Fin ActCount → Fin DCount → Bool)
    (writesNat : Fin ActCount → Fin NCount → Bool)
    (writesSet : Fin ActCount → Fin SCount → Bool)
    (guardPhase : Fin ActCount → Fin PCount → Option (Fin PhaseCount))
    (tauPhaseExpr : Fin TauCount → Fin PCount → PhaseExpr PhaseCount)
    (vPhaseClass : Fin PCount → Fin PhaseCount → Nat)
    (vData : Fin DCount → Bool)
    (vNat : Fin NCount → Bool)
    (vSet : Fin SCount → Bool) : Bool :=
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
    let setOk := finAll SCount (fun c => !(writesSet ta c && vSet c))
    phaseOk && dataOk && natOk && setOk)

structure SlotModel (V W : Type) (PCount PhaseCount DCount NCount SCount ActCount TauCount TierCount : Nat) where
  tauLe : TauCount ≤ ActCount
  defaultPhase : Fin PhaseCount
  defaultVal : V
  -- Per-action slot read/write masks (actions `0 .. TauCount-1` are prioritized tau actions).
  readsPhase : Fin ActCount → Fin PCount → Bool
  writesPhase : Fin ActCount → Fin PCount → Bool
  readsData : Fin ActCount → Fin DCount → Bool
  writesData : Fin ActCount → Fin DCount → Bool
  readsNat : Fin ActCount → Fin NCount → Bool
  writesNat : Fin ActCount → Fin NCount → Bool
  readsSet : Fin ActCount → Fin SCount → Bool
  writesSet : Fin ActCount → Fin SCount → Bool
  -- Optional exact phase guard and interval nat/set-cardinality guards per action.
  guardPhase : Fin ActCount → Fin PCount → Option (Fin PhaseCount)
  guardNat : Fin ActCount → Fin NCount → NatRange
  guardSet : Fin ActCount → Fin SCount → NatRange
  -- Composite lexicographic measure tables (tiers `0 .. TierCount-1`, tier `0` most significant).
  phaseTier : Fin PCount → Fin TierCount
  phaseRank : Fin PCount → Fin PhaseCount → Nat
  natTier : Fin NCount → Fin TierCount
  natMeasureKind : Fin NCount → NatMeasureKind
  setTier : Fin SCount → Fin TierCount
  setMeasureKind : Fin SCount → NatMeasureKind
  tauStrictTier : Fin TauCount → Fin TierCount
  -- Tau phase/nat/set update descriptors.
  tauPhaseExpr : Fin TauCount → Fin PCount → PhaseExpr PhaseCount
  tauNatOp : Fin TauCount → Fin NCount → TauNatOp
  tauSetOp : Fin TauCount → Fin SCount → TauSetOp
  -- Observation mask/classification for invariants (`safe`).
  obsPhaseClass : Fin PCount → Fin PhaseCount → Nat
  obsData : Fin DCount → Bool
  obsNat : Fin NCount → Bool
  obsSet : Fin SCount → Bool
  -- Constrained state-constraint view & optional monotone upper bounds (`CONSTRAINT`).
  consPhaseClass : Fin PCount → Fin PhaseCount → Nat
  consData : Fin DCount → Bool
  consNat : Fin NCount → Bool
  consSet : Fin SCount → Bool
  consNatUpper : Fin NCount → Option Nat
  consSetUpper : Fin SCount → Option Nat
  -- Diamond-invariant action-property view (`[][A]_sub`).
  actObsPhaseClass : Fin PCount → Fin PhaseCount → Nat
  actObsData : Fin DCount → Bool
  actObsNat : Fin NCount → Bool
  actObsSet : Fin SCount → Bool
  -- Kernel-checked structural obligations (discharged by `decide` on each lowered instance).
  guardReadsOk :
    finAll ActCount (fun a =>
      finAll PCount (fun i =>
        match guardPhase a i with
        | none => true
        | some _ => readsPhase a i) &&
      finAll NCount (fun k =>
        if (guardNat a k).isConstrained then readsNat a k else true) &&
      finAll SCount (fun c =>
        if (guardSet a c).isConstrained then readsSet a c else true)) = true
  tauNatConsistent :
    finAll TauCount (fun t =>
      finAll NCount (fun k =>
        let a : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt tauLe⟩
        match tauNatOp t k with
        | .keep => !writesNat a k
        | .dec _ => writesNat a k && readsNat a k
        | .inc _ => writesNat a k && readsNat a k
        | .setConst _ => writesNat a k
        | .other => writesNat a k)) = true
  tauSetConsistent :
    finAll TauCount (fun t =>
      finAll SCount (fun c =>
        let a : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt tauLe⟩
        match tauSetOp t c with
        | .keep => !writesSet a c
        | .erase => writesSet a c && readsSet a c
        | .clear => writesSet a c && readsSet a c
        | .insert => writesSet a c && readsSet a c
        | .constCard _ => writesSet a c
        | .other => writesSet a c)) = true
  allCommute :
    finAll TauCount (fun t =>
      let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt tauLe⟩
      finAll ActCount (fun a =>
        decide (ta.val = a.val) ||
        finAny PCount (fun i =>
          match guardPhase ta i, guardPhase a i with
          | some p1, some p2 => decide (p1 ≠ p2)
          | _, _ => false) ||
        finAny NCount (fun k => NatRange.mutex (guardNat ta k) (guardNat a k)) ||
        finAny SCount (fun c => NatRange.mutex (guardSet ta c) (guardSet a c)) ||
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
         finAll SCount (fun c =>
            !(writesSet ta c && readsSet a c) &&
            !(writesSet ta c && writesSet a c) &&
            !(writesSet a c && readsSet ta c))))) = true
  allMeasureDecrease :
    finAll TauCount (fun t =>
      let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt tauLe⟩
      let r := tauStrictTier t
      let phaseNonInc :=
        finAll PCount (fun i =>
          if decide ((phaseTier i).val ≤ r.val) && writesPhase ta i then
            finAll PhaseCount (fun p => decide (phaseRank i p = 0)) ||
            match guardPhase ta i with
            | some src => (tauPhaseExpr t i).allTargets (fun dst => decide (phaseRank i dst ≤ phaseRank i src))
            | none => false
          else true)
      let natNonInc :=
        finAll NCount (fun k =>
          if decide ((natTier k).val ≤ r.val) && writesNat ta k then
            match natMeasureKind k, tauNatOp t k with
            | .none, _ => true
            | .direct, .dec _ => true
            | .toBound _, .inc _ => true
            | _, _ => false
          else true)
      let setNonInc :=
        finAll SCount (fun c =>
          if decide ((setTier c).val ≤ r.val) && writesSet ta c then
            match setMeasureKind c, tauSetOp t c with
            | .none, _ => true
            | .direct, .erase => true
            | .direct, .clear => true
            | .toBound _, .insert => true
            | _, _ => false
          else true)
      let phaseStrict :=
        finAny PCount (fun i =>
          if decide (phaseTier i = r) && writesPhase ta i then
            match guardPhase ta i with
            | some src => (tauPhaseExpr t i).allTargets (fun dst => decide (phaseRank i dst < phaseRank i src))
            | none => false
          else false)
      let natStrict :=
        finAny NCount (fun k =>
          if decide (natTier k = r) && writesNat ta k then
            match natMeasureKind k, tauNatOp t k with
            | .direct, .dec d => decide (d > 0)
            | .toBound _, .inc d => decide (d > 0)
            | _, _ => false
          else false)
      let setStrict :=
        finAny SCount (fun c =>
          if decide (setTier c = r) && writesSet ta c then
            match setMeasureKind c, tauSetOp t c with
            | .direct, .erase => true
            | .direct, .clear => true
            | .toBound _, .insert => true
            | _, _ => false
          else false)
      phaseNonInc && natNonInc && setNonInc && (phaseStrict || natStrict || setStrict)) = true
  allObsPreserved :
    viewPreservedCheck tauLe defaultPhase writesPhase writesData writesNat writesSet
      guardPhase tauPhaseExpr obsPhaseClass obsData obsNat obsSet = true
  allConsPreserved :
    (viewPreservedCheck tauLe defaultPhase writesPhase writesData writesNat writesSet
      guardPhase tauPhaseExpr consPhaseClass consData consNat consSet &&
    finAll TauCount (fun t =>
      let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt tauLe⟩
      finAll NCount (fun k =>
        match consNatUpper k with
        | none => true
        | some b =>
          if writesNat ta k then
            match tauNatOp t k with
            | .dec _ => true
            | .setConst v => decide (v ≤ b)
            | _ => false
          else true) &&
      finAll SCount (fun c =>
        match consSetUpper c with
        | none => true
        | some b =>
          if writesSet ta c then
            match tauSetOp t c with
            | .erase | .clear => true
            | .constCard k => decide (k ≤ b)
            | _ => false
          else true))) = true
  allActObsPreserved :
    viewPreservedCheck tauLe defaultPhase writesPhase writesData writesNat writesSet
      guardPhase tauPhaseExpr actObsPhaseClass actObsData actObsNat actObsSet = true
  -- Semantic leaves (total over masked read views).
  initial : State V PCount PhaseCount DCount NCount SCount → Prop
  tauGuard : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Prop
  tauCond : Fin TauCount → Nat → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Prop
  tauData : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin DCount → V
  tauNatOther : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin NCount → Nat
  tauSetElem : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin SCount → V
  tauSetConst : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin SCount → (k : Nat) → Fin k → V
  tauSetOther : Fin TauCount → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin SCount → FinSet V
  actGuard : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Prop
  actPhase : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin PCount → Fin PhaseCount
  actData : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin DCount → V
  actNat : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin NCount → Nat
  actSet : Fin ActCount → W → (Fin PCount → Fin PhaseCount) → (Fin DCount → V) → (Fin NCount → Nat) → (Fin SCount → FinSet V) → Fin SCount → FinSet V
  observe : View V PCount DCount NCount SCount → Prop
  initObserve : State V PCount PhaseCount DCount NCount SCount → Prop
  constraintPred : View V PCount DCount NCount SCount → Prop
  actionObserve : Nat → View V PCount DCount NCount SCount → View V PCount DCount NCount SCount → Prop
  actionSub : Nat → View V PCount DCount NCount SCount → V

namespace SlotModel
variable {V W : Type} {PCount PhaseCount DCount NCount SCount ActCount TauCount TierCount : Nat}
variable (m : SlotModel V W PCount PhaseCount DCount NCount SCount ActCount TauCount TierCount)

def tauAct (t : Fin TauCount) : Fin ActCount :=
  ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩

def maskPhase (mask : Fin PCount → Bool) (p : Fin PCount → Fin PhaseCount) : Fin PCount → Fin PhaseCount :=
  fun i => if mask i then p i else m.defaultPhase

def maskData (mask : Fin DCount → Bool) (d : Fin DCount → V) : Fin DCount → V :=
  fun j => if mask j then d j else m.defaultVal

def phaseGuardHolds (a : Fin ActCount) (p : Fin PCount → Fin PhaseCount) : Prop :=
  ∀ i ph, m.guardPhase a i = some ph → p i = ph

def natGuardHolds (a : Fin ActCount) (n : Fin NCount → Nat) : Prop :=
  ∀ k, (m.guardNat a k).holds (n k)

def setGuardHolds (a : Fin ActCount) (s : Fin SCount → FinSet V) : Prop :=
  ∀ c, (m.guardSet a c).holds (FinSet.card (s c))

def tauNatGuard (t : Fin TauCount) (n : Fin NCount → Nat) : Prop :=
  ∀ k, m.natTier k = m.tauStrictTier t →
    match m.natMeasureKind k, m.tauNatOp t k with
    | .direct, .dec d => d ≤ n k
    | .toBound b, .inc d => n k + d ≤ b
    | _, _ => True

def tauSetGuard (t : Fin TauCount)
    (mp : Fin PCount → Fin PhaseCount) (md : Fin DCount → V) (mn : Fin NCount → Nat) (ms : Fin SCount → FinSet V) : Prop :=
  ∀ c, m.setTier c = m.tauStrictTier t →
    match m.setMeasureKind c, m.tauSetOp t c with
    | .direct, .erase => m.tauSetElem t mp md mn ms c ∈ ms c
    | .direct, .clear => 0 < FinSet.card (ms c)
    | .toBound b, .insert => m.tauSetElem t mp md mn ms c ∉ ms c ∧ FinSet.card (ms c) + 1 ≤ b
    | _, _ => True

def tauEnabled (t : Fin TauCount) (s : State V PCount PhaseCount DCount NCount SCount) : Prop :=
  let ta := m.tauAct t
  let mp := m.maskPhase (m.readsPhase ta) s.1
  let md := m.maskData (m.readsData ta) s.2.1
  let mn := maskNat (m.readsNat ta) s.2.2.1
  let ms := maskSet (m.readsSet ta) s.2.2.2
  m.phaseGuardHolds ta s.1 ∧
  m.natGuardHolds ta s.2.2.1 ∧
  m.setGuardHolds ta s.2.2.2 ∧
  m.tauNatGuard t s.2.2.1 ∧
  m.tauSetGuard t mp md mn ms ∧
  m.tauGuard t mp md mn ms

def tauApply (t : Fin TauCount) (s : State V PCount PhaseCount DCount NCount SCount) :
    State V PCount PhaseCount DCount NCount SCount :=
  let ta := m.tauAct t
  let mp := m.maskPhase (m.readsPhase ta) s.1
  let md := m.maskData (m.readsData ta) s.2.1
  let mn := maskNat (m.readsNat ta) s.2.2.1
  let ms := maskSet (m.readsSet ta) s.2.2.2
  ( fun i => if m.writesPhase ta i then (m.tauPhaseExpr t i).eval (fun cid => m.tauCond t cid mp md mn ms) else s.1 i,
    fun j => if m.writesData ta j then m.tauData t mp md mn ms j else s.2.1 j,
    fun k => if m.writesNat ta k then
      match m.tauNatOp t k with
      | .keep => s.2.2.1 k
      | .dec d => mn k - d
      | .inc d => mn k + d
      | .setConst v => v
      | .other => m.tauNatOther t mp md mn ms k
    else s.2.2.1 k,
    fun c => if m.writesSet ta c then
      match m.tauSetOp t c with
      | .keep => s.2.2.2 c
      | .erase => FinSet.erase (m.tauSetElem t mp md mn ms c) (ms c)
      | .clear => FinSet.empty
      | .insert => FinSet.insert (m.tauSetElem t mp md mn ms c) (ms c)
      | .constCard k => FinSet.ofFn (m.tauSetConst t mp md mn ms c k)
      | .other => m.tauSetOther t mp md mn ms c
    else s.2.2.2 c )

def tauStep (t : Fin TauCount) (s u : State V PCount PhaseCount DCount NCount SCount) : Prop :=
  m.tauEnabled t s ∧ u = m.tauApply t s

def nonTauStep (a : Fin ActCount) (s u : State V PCount PhaseCount DCount NCount SCount) : Prop :=
  ∃ w : W,
    let mp := m.maskPhase (m.readsPhase a) s.1
    let md := m.maskData (m.readsData a) s.2.1
    let mn := maskNat (m.readsNat a) s.2.2.1
    let ms := maskSet (m.readsSet a) s.2.2.2
    m.phaseGuardHolds a s.1 ∧
    m.natGuardHolds a s.2.2.1 ∧
    m.setGuardHolds a s.2.2.2 ∧
    m.actGuard a w mp md mn ms ∧
    u = ( fun i => if m.writesPhase a i then m.actPhase a w mp md mn ms i else s.1 i,
          fun j => if m.writesData a j then m.actData a w mp md mn ms j else s.2.1 j,
          fun k => if m.writesNat a k then m.actNat a w mp md mn ms k else s.2.2.1 k,
          fun c => if m.writesSet a c then m.actSet a w mp md mn ms c else s.2.2.2 c )

def actionStep (a : Fin ActCount) (s u : State V PCount PhaseCount DCount NCount SCount) : Prop :=
  if h : a.val < TauCount then
    m.tauStep ⟨a.val, h⟩ s u
  else
    m.nonTauStep a s u

def tauAll (s u : State V PCount PhaseCount DCount NCount SCount) : Prop :=
  ∃ t : Fin TauCount, m.tauStep t s u

def tauPrio (s u : State V PCount PhaseCount DCount NCount SCount) : Prop :=
  ∃ t : Fin TauCount, m.tauStep t s u ∧ ∀ t' : Fin TauCount, t'.val < t.val → ¬ m.tauEnabled t' s

def tierVal (s : State V PCount PhaseCount DCount NCount SCount) (tr : Fin TierCount) : Nat :=
  foldlAdd (fun i => if m.phaseTier i = tr then m.phaseRank i (s.1 i) else 0) (List.finRange PCount) +
  foldlAdd (fun k => if m.natTier k = tr then (m.natMeasureKind k).eval (s.2.2.1 k) else 0) (List.finRange NCount) +
  foldlAdd (fun c => if m.setTier c = tr then (m.setMeasureKind c).eval (FinSet.card (s.2.2.2 c)) else 0) (List.finRange SCount)

def measure (s : State V PCount PhaseCount DCount NCount SCount) : LexTuple TierCount :=
  LexTuple.ofFn (m.tierVal s)

def slotView (vPhaseClass : Fin PCount → Fin PhaseCount → Nat)
    (vData : Fin DCount → Bool) (vNat : Fin NCount → Bool) (vSet : Fin SCount → Bool)
    (s : State V PCount PhaseCount DCount NCount SCount) : View V PCount DCount NCount SCount :=
  ( fun i => vPhaseClass i (s.1 i),
    fun j => if vData j then s.2.1 j else m.defaultVal,
    fun k => if vNat k then s.2.2.1 k else 0,
    fun c => if vSet c then s.2.2.2 c else FinSet.empty )

def obsView (s : State V PCount PhaseCount DCount NCount SCount) : View V PCount DCount NCount SCount :=
  m.slotView m.obsPhaseClass m.obsData m.obsNat m.obsSet s

def consView (s : State V PCount PhaseCount DCount NCount SCount) : View V PCount DCount NCount SCount :=
  m.slotView m.consPhaseClass m.consData m.consNat m.consSet s

def actObsView (s : State V PCount PhaseCount DCount NCount SCount) : View V PCount DCount NCount SCount :=
  m.slotView m.actObsPhaseClass m.actObsData m.actObsNat m.actObsSet s

def concrete : System (State V PCount PhaseCount DCount NCount SCount) where
  initial := m.initial
  next s t := ∃ a : Fin ActCount, m.actionStep a s t
  safe s := m.observe (m.obsView s)

def reduced : System (State V PCount PhaseCount DCount NCount SCount) :=
  ConfluenceRule.reduced m.concrete m.tauPrio

def constrainedConcrete : ConstrainedSystem (State V PCount PhaseCount DCount NCount SCount) where
  toSystem := m.concrete
  initSafe := m.initObserve
  constraint s :=
    m.constraintPred (m.consView s) ∧
    (∀ k b, m.consNatUpper k = some b → s.2.2.1 k ≤ b) ∧
    (∀ c b, m.consSetUpper c = some b → FinSet.card (s.2.2.2 c) ≤ b)
  actionConstraint _ _ := True
  actionSafe s t :=
    ∀ p : Nat, m.actionObserve p (m.actObsView s) (m.actObsView t) ∨
      m.actionSub p (m.actObsView s) = m.actionSub p (m.actObsView t)

def constrainedReduced : ConstrainedSystem (State V PCount PhaseCount DCount NCount SCount) :=
  ConfluenceRule.reducedConstrained m.constrainedConcrete m.tauPrio

private theorem tauStep_is_actionStep (t : Fin TauCount)
    (s u : State V PCount PhaseCount DCount NCount SCount) (h : m.tauStep t s u) :
    m.actionStep (m.tauAct t) s u := by
  unfold actionStep tauAct
  split
  · exact h
  · rename_i h'
    exact False.elim (h' t.isLt)

private theorem tauPrio_sub_aux (s u : State V PCount PhaseCount DCount NCount SCount)
    (h : m.tauPrio s u) : m.tauAll s u := by
  obtain ⟨t, ht, _⟩ := h
  exact ⟨t, ht⟩

private theorem tau_sub_aux (s u : State V PCount PhaseCount DCount NCount SCount)
    (h : m.tauAll s u) : m.concrete.next s u := by
  obtain ⟨t, ht⟩ := h
  exact ⟨m.tauAct t, m.tauStep_is_actionStep t s u ht⟩

private theorem tau_det_aux (s u₁ u₂ : State V PCount PhaseCount DCount NCount SCount)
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

private theorem tau_wf_aux (s u : State V PCount PhaseCount DCount NCount SCount)
    (h : m.tauAll s u) : LexTuple.lt (m.measure u) (m.measure s) := by
  obtain ⟨t, ⟨hpg, _, _, hng, hsg, _⟩, rfl⟩ := h
  have hall := finAll_eq_true m.allMeasureDecrease t
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hall
  obtain ⟨⟨⟨hPhaseNonInc, hNatNonInc⟩, hSetNonInc⟩, hStrict⟩ := hall
  have hPhaseLe : ∀ tr : Fin TierCount, tr.val ≤ (m.tauStrictTier t).val →
      ∀ i ∈ List.finRange PCount,
        (if m.phaseTier i = tr then m.phaseRank i ((m.tauApply t s).1 i) else 0) ≤
        (if m.phaseTier i = tr then m.phaseRank i (s.1 i) else 0) := by
    intro tr htr i _
    by_cases htier : m.phaseTier i = tr
    · simp only [htier, ite_true]
      have hle_r : (m.phaseTier i).val ≤ (m.tauStrictTier t).val := by rw [htier]; exact htr
      have hi := finAll_eq_true hPhaseNonInc i
      by_cases hw : m.writesPhase (m.tauAct t) i = true
      · have hw' : m.writesPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = true := hw
        simp only [hle_r, decide_true, hw', and_self, ite_true, Bool.or_eq_true] at hi
        dsimp only [tauApply]
        simp only [hw, ite_true]
        rcases hi with hzero | hguard
        · have hz1 : m.phaseRank i ((m.tauPhaseExpr t i).eval (fun cid => m.tauCond t cid
              (m.maskPhase (m.readsPhase (m.tauAct t)) s.1)
              (m.maskData (m.readsData (m.tauAct t)) s.2.1)
              (maskNat (m.readsNat (m.tauAct t)) s.2.2.1)
              (maskSet (m.readsSet (m.tauAct t)) s.2.2.2))) = 0 :=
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
    · simp [htier]
  have hNatLe : ∀ tr : Fin TierCount, tr.val ≤ (m.tauStrictTier t).val →
      ∀ k ∈ List.finRange NCount,
        (if m.natTier k = tr then (m.natMeasureKind k).eval ((m.tauApply t s).2.2.1 k) else 0) ≤
        (if m.natTier k = tr then (m.natMeasureKind k).eval (s.2.2.1 k) else 0) := by
    intro tr htr k _
    by_cases htier : m.natTier k = tr
    · simp only [htier, ite_true]
      have hle_r : (m.natTier k).val ≤ (m.tauStrictTier t).val := by rw [htier]; exact htr
      have hk := finAll_eq_true hNatNonInc k
      have hcons := finAll_eq_true (finAll_eq_true m.tauNatConsistent t) k
      by_cases hw : m.writesNat (m.tauAct t) k = true
      · have hw' : m.writesNat ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ k = true := hw
        simp only [hle_r, decide_true, hw', and_self, ite_true] at hk
        dsimp only [tauApply]
        simp only [hw, ite_true]
        cases hmk : m.natMeasureKind k with
        | none => simp [NatMeasureKind.eval]
        | direct =>
          cases hop : m.tauNatOp t k with
          | dec d =>
            simp only [hop, Bool.and_eq_true] at hcons
            have hrn : m.readsNat (m.tauAct t) k = true := hcons.2
            simp only [NatMeasureKind.eval, maskNat, hrn, ite_true]
            omega
          | keep | inc _ | setConst _ | other => simp [hmk, hop] at hk
        | toBound b =>
          cases hop : m.tauNatOp t k with
          | inc d =>
            simp only [hop, Bool.and_eq_true] at hcons
            have hrn : m.readsNat (m.tauAct t) k = true := hcons.2
            simp only [NatMeasureKind.eval, maskNat, hrn, ite_true]
            omega
          | keep | dec _ | setConst _ | other => simp [hmk, hop] at hk
      · have hwf : m.writesNat (m.tauAct t) k = false := Bool.eq_false_iff.mpr hw
        simp [tauApply, hwf]
    · simp [htier]
  have hSetLe : ∀ tr : Fin TierCount, tr.val ≤ (m.tauStrictTier t).val →
      ∀ c ∈ List.finRange SCount,
        (if m.setTier c = tr then (m.setMeasureKind c).eval (FinSet.card ((m.tauApply t s).2.2.2 c)) else 0) ≤
        (if m.setTier c = tr then (m.setMeasureKind c).eval (FinSet.card (s.2.2.2 c)) else 0) := by
    intro tr htr c _
    by_cases htier : m.setTier c = tr
    · simp only [htier, ite_true]
      have hle_r : (m.setTier c).val ≤ (m.tauStrictTier t).val := by rw [htier]; exact htr
      have hc := finAll_eq_true hSetNonInc c
      have hcons := finAll_eq_true (finAll_eq_true m.tauSetConsistent t) c
      by_cases hw : m.writesSet (m.tauAct t) c = true
      · have hw' : m.writesSet ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ c = true := hw
        simp only [hle_r, decide_true, hw', and_self, ite_true] at hc
        dsimp only [tauApply]
        simp only [hw, ite_true]
        cases hmk : m.setMeasureKind c with
        | none => simp [NatMeasureKind.eval]
        | direct =>
          cases hop : m.tauSetOp t c with
          | erase =>
            simp only [hop, Bool.and_eq_true] at hcons
            have hrs : m.readsSet (m.tauAct t) c = true := hcons.2
            simp only [NatMeasureKind.eval, maskSet, hrs, ite_true]
            exact FinSet.card_erase_le
          | clear =>
            simp [NatMeasureKind.eval, FinSet.card_empty]
          | keep | insert | constCard _ | other => simp [hmk, hop] at hc
        | toBound b =>
          cases hop : m.tauSetOp t c with
          | insert =>
            simp only [hop, Bool.and_eq_true] at hcons
            have hrs : m.readsSet (m.tauAct t) c = true := hcons.2
            simp only [NatMeasureKind.eval, maskSet, hrs, ite_true]
            exact Nat.sub_le_sub_left FinSet.card_le_insert b
          | keep | erase | clear | constCard _ | other => simp [hmk, hop] at hc
      · have hwf : m.writesSet (m.tauAct t) c = false := Bool.eq_false_iff.mpr hw
        simp [tauApply, hwf]
    · simp [htier]
  unfold measure
  refine LexTuple.lt_of_le_lt (r := m.tauStrictTier t) ?_ ?_
  · intro tr htr
    have hle := Nat.le_of_lt htr
    unfold tierVal
    have h1 := foldlAdd_le _ _ (List.finRange PCount) (hPhaseLe tr hle)
    have h2 := foldlAdd_le _ _ (List.finRange NCount) (hNatLe tr hle)
    have h3 := foldlAdd_le _ _ (List.finRange SCount) (hSetLe tr hle)
    omega
  · unfold tierVal
    have h1 := foldlAdd_le _ _ (List.finRange PCount) (hPhaseLe (m.tauStrictTier t) (Nat.le_refl _))
    have h2 := foldlAdd_le _ _ (List.finRange NCount) (hNatLe (m.tauStrictTier t) (Nat.le_refl _))
    have h3 := foldlAdd_le _ _ (List.finRange SCount) (hSetLe (m.tauStrictTier t) (Nat.le_refl _))
    rcases hStrict with (hPStrict | hNStrict) | hSStrict
    · obtain ⟨i, hi⟩ := finAny_eq_true hPStrict
      have hPLt : foldlAdd (fun i => if m.phaseTier i = m.tauStrictTier t then m.phaseRank i ((m.tauApply t s).1 i) else 0) (List.finRange PCount) <
          foldlAdd (fun i => if m.phaseTier i = m.tauStrictTier t then m.phaseRank i (s.1 i) else 0) (List.finRange PCount) := by
        refine foldlAdd_lt _ _ (List.finRange PCount) (hPhaseLe (m.tauStrictTier t) (Nat.le_refl _)) ⟨i, List.mem_finRange i, ?_⟩
        by_cases hcond : decide (m.phaseTier i = m.tauStrictTier t) = true ∧ m.writesPhase (m.tauAct t) i = true
        · obtain ⟨htier_d, hw⟩ := hcond
          have htier : m.phaseTier i = m.tauStrictTier t := decide_eq_true_eq.mp htier_d
          have hw' : m.writesPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = true := hw
          simp only [htier, decide_true, hw', and_self, ite_true] at hi
          cases hgp : m.guardPhase (m.tauAct t) i with
          | none =>
            have hgp' : m.guardPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = none := hgp
            simp [hgp'] at hi
          | some src =>
            have hgp' : m.guardPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = some src := hgp
            simp only [hgp'] at hi
            have hsrc : s.1 i = src := hpg i src hgp
            dsimp only [tauApply]
            simp only [htier, ite_true, hw, hsrc]
            exact decide_eq_true_eq.mp (PhaseExpr.eval_satisfies _ _ _ hi)
        · split at hi
          · exact False.elim (hcond ‹_›)
          · cases hi
      omega
    · obtain ⟨k, hk⟩ := finAny_eq_true hNStrict
      have hNLt : foldlAdd (fun k => if m.natTier k = m.tauStrictTier t then (m.natMeasureKind k).eval ((m.tauApply t s).2.2.1 k) else 0) (List.finRange NCount) <
          foldlAdd (fun k => if m.natTier k = m.tauStrictTier t then (m.natMeasureKind k).eval (s.2.2.1 k) else 0) (List.finRange NCount) := by
        refine foldlAdd_lt _ _ (List.finRange NCount) (hNatLe (m.tauStrictTier t) (Nat.le_refl _)) ⟨k, List.mem_finRange k, ?_⟩
        have hcons := finAll_eq_true (finAll_eq_true m.tauNatConsistent t) k
        by_cases hcond : decide (m.natTier k = m.tauStrictTier t) = true ∧ m.writesNat (m.tauAct t) k = true
        · obtain ⟨htier_d, hw⟩ := hcond
          have htier : m.natTier k = m.tauStrictTier t := decide_eq_true_eq.mp htier_d
          have hgk := hng k htier
          have hw' : m.writesNat ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ k = true := hw
          simp only [htier, decide_true, hw', and_self, ite_true] at hk
          cases hmk : m.natMeasureKind k with
          | none => simp [hmk] at hk
          | direct =>
            cases hop : m.tauNatOp t k with
            | dec d =>
              simp only [hmk, hop, decide_eq_true_eq] at hk hgk
              simp only [hop, Bool.and_eq_true] at hcons
              have hrn : m.readsNat (m.tauAct t) k = true := hcons.2
              dsimp only [tauApply]
              simp only [htier, ite_true, hw, hop, NatMeasureKind.eval, maskNat, hrn]
              omega
            | keep | inc _ | setConst _ | other => simp [hmk, hop] at hk
          | toBound b =>
            cases hop : m.tauNatOp t k with
            | inc d =>
              simp only [hmk, hop, decide_eq_true_eq] at hk hgk
              simp only [hop, Bool.and_eq_true] at hcons
              have hrn : m.readsNat (m.tauAct t) k = true := hcons.2
              dsimp only [tauApply]
              simp only [htier, ite_true, hw, hop, NatMeasureKind.eval, maskNat, hrn]
              omega
            | keep | dec _ | setConst _ | other => simp [hmk, hop] at hk
        · split at hk
          · exact False.elim (hcond ‹_›)
          · cases hk
      omega
    · obtain ⟨c, hc⟩ := finAny_eq_true hSStrict
      have hSLt : foldlAdd (fun c => if m.setTier c = m.tauStrictTier t then (m.setMeasureKind c).eval (FinSet.card ((m.tauApply t s).2.2.2 c)) else 0) (List.finRange SCount) <
          foldlAdd (fun c => if m.setTier c = m.tauStrictTier t then (m.setMeasureKind c).eval (FinSet.card (s.2.2.2 c)) else 0) (List.finRange SCount) := by
        refine foldlAdd_lt _ _ (List.finRange SCount) (hSetLe (m.tauStrictTier t) (Nat.le_refl _)) ⟨c, List.mem_finRange c, ?_⟩
        have hcons := finAll_eq_true (finAll_eq_true m.tauSetConsistent t) c
        by_cases hcond : decide (m.setTier c = m.tauStrictTier t) = true ∧ m.writesSet (m.tauAct t) c = true
        · obtain ⟨htier_d, hw⟩ := hcond
          have htier : m.setTier c = m.tauStrictTier t := decide_eq_true_eq.mp htier_d
          have hsgc := hsg c htier
          have hw' : m.writesSet ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ c = true := hw
          simp only [htier, decide_true, hw', and_self, ite_true] at hc
          cases hmk : m.setMeasureKind c with
          | none => simp [hmk] at hc
          | direct =>
            cases hop : m.tauSetOp t c with
            | erase =>
              simp only [hop, Bool.and_eq_true] at hcons
              have hrs : m.readsSet (m.tauAct t) c = true := hcons.2
              simp only [hmk, hop, maskSet, hrs, ite_true] at hsgc
              dsimp only [tauApply]
              simp only [htier, ite_true, hw, hop, NatMeasureKind.eval, maskSet, hrs]
              exact FinSet.card_erase_lt hsgc
            | clear =>
              simp only [hop, Bool.and_eq_true] at hcons
              have hrs : m.readsSet (m.tauAct t) c = true := hcons.2
              simp only [hmk, hop, maskSet, hrs, ite_true] at hsgc
              dsimp only [tauApply]
              simp only [htier, ite_true, hw, hop, NatMeasureKind.eval, FinSet.card_empty]
              exact hsgc
            | keep | insert | constCard _ | other => simp [hmk, hop] at hc
          | toBound b =>
            cases hop : m.tauSetOp t c with
            | insert =>
              simp only [hop, Bool.and_eq_true] at hcons
              have hrs : m.readsSet (m.tauAct t) c = true := hcons.2
              simp only [hmk, hop, maskSet, hrs, ite_true] at hsgc
              dsimp only [tauApply]
              simp only [htier, ite_true, hw, hop, NatMeasureKind.eval, maskSet, hrs]
              rw [FinSet.card_insert_eq hsgc.1]
              omega
            | keep | erase | clear | constCard _ | other => simp [hmk, hop] at hc
        · split at hc
          · exact False.elim (hcond ‹_›)
          · cases hc
      omega

private theorem view_preserved
    (vPhaseClass : Fin PCount → Fin PhaseCount → Nat)
    (vData : Fin DCount → Bool) (vNat : Fin NCount → Bool) (vSet : Fin SCount → Bool)
    (hcheck : viewPreservedCheck m.tauLe m.defaultPhase m.writesPhase m.writesData m.writesNat m.writesSet
      m.guardPhase m.tauPhaseExpr vPhaseClass vData vNat vSet = true)
    (t : Fin TauCount) (s : State V PCount PhaseCount DCount NCount SCount)
    (hpg : m.phaseGuardHolds (m.tauAct t) s.1) :
    m.slotView vPhaseClass vData vNat vSet (m.tauApply t s) =
    m.slotView vPhaseClass vData vNat vSet s := by
  have hall := finAll_eq_true hcheck t
  simp only [Bool.and_eq_true] at hall
  obtain ⟨⟨⟨hPhaseOk, hDataOk⟩, hNatOk⟩, hSetOk⟩ := hall
  unfold slotView
  apply Prod.ext
  · funext i
    have hi := finAll_eq_true hPhaseOk i
    by_cases hw : m.writesPhase (m.tauAct t) i = true
    · have hw' : m.writesPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = true := hw
      simp only [hw', ite_true, Bool.or_eq_true] at hi
      simp only [tauApply, hw, ite_true]
      rcases hi with hconst | hguard
      · have h1 : vPhaseClass i ((m.tauPhaseExpr t i).eval (fun cid => m.tauCond t cid
            (m.maskPhase (m.readsPhase (m.tauAct t)) s.1)
            (m.maskData (m.readsData (m.tauAct t)) s.2.1)
            (maskNat (m.readsNat (m.tauAct t)) s.2.2.1)
            (maskSet (m.readsSet (m.tauAct t)) s.2.2.2))) = vPhaseClass i m.defaultPhase :=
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
          have hsrc : s.1 i = src := hpg i src hgp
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
      · funext c
        have hc := finAll_eq_true hSetOk c
        by_cases ho : vSet c = true
        · simp only [ho, Bool.and_true, Bool.not_eq_true'] at hc
          have hc' : m.writesSet (m.tauAct t) c = false := hc
          simp [tauApply, ho, hc']
        · have hof : vSet c = false := Bool.eq_false_iff.mpr ho
          simp [hof]

private theorem tau_safe_bwd_aux (s u : State V PCount PhaseCount DCount NCount SCount)
    (h : m.tauAll s u) (hsu : m.concrete.safe u) : m.concrete.safe s := by
  obtain ⟨t, ⟨hpg, _, _, _, _, _⟩, rfl⟩ := h
  have hobs : m.obsView (m.tauApply t s) = m.obsView s :=
    m.view_preserved m.obsPhaseClass m.obsData m.obsNat m.obsSet m.allObsPreserved t s hpg
  change m.observe (m.obsView s)
  rw [← hobs]
  exact hsu

private theorem tau_constraint_fwd_aux (s u : State V PCount PhaseCount DCount NCount SCount)
    (h : m.tauAll s u) (hcs : m.constrainedConcrete.constraint s) :
    m.constrainedConcrete.constraint u := by
  obtain ⟨t, ⟨hpg, _, _, _, _, _⟩, rfl⟩ := h
  have hconsAll := m.allConsPreserved
  simp only [Bool.and_eq_true] at hconsAll
  obtain ⟨hConsView, hConsBounds⟩ := hconsAll
  have hbt := finAll_eq_true hConsBounds t
  simp only [Bool.and_eq_true] at hbt
  obtain ⟨hNatUp, hSetUp⟩ := hbt
  obtain ⟨hPred, hNatBound, hSetBound⟩ := hcs
  refine ⟨?_, ?_, ?_⟩
  · have hv : m.consView (m.tauApply t s) = m.consView s :=
      m.view_preserved m.consPhaseClass m.consData m.consNat m.consSet hConsView t s hpg
    change m.constraintPred (m.consView (m.tauApply t s))
    rw [hv]
    exact hPred
  · intro k b hkb
    have hk := finAll_eq_true hNatUp k
    simp only [hkb] at hk
    have hprev := hNatBound k b hkb
    by_cases hw : m.writesNat (m.tauAct t) k = true
    · have hw' : m.writesNat ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ k = true := hw
      simp only [hw', ite_true] at hk
      have hcons := finAll_eq_true (finAll_eq_true m.tauNatConsistent t) k
      cases hop : m.tauNatOp t k with
      | dec d =>
        simp only [hop, Bool.and_eq_true] at hcons
        have hrn : m.readsNat (m.tauAct t) k = true := hcons.2
        simp only [tauApply, hw, ite_true, hop, maskNat, hrn]
        omega
      | setConst v =>
        simp only [hop, decide_eq_true_eq] at hk
        simp only [tauApply, hw, ite_true, hop]
        exact hk
      | keep | inc _ | other => simp [hop] at hk
    · have hwf : m.writesNat (m.tauAct t) k = false := Bool.eq_false_iff.mpr hw
      simp only [tauApply, hwf, Bool.false_eq_true, ite_false]
      exact hprev
  · intro c b hcb
    have hc := finAll_eq_true hSetUp c
    simp only [hcb] at hc
    have hprev := hSetBound c b hcb
    by_cases hw : m.writesSet (m.tauAct t) c = true
    · have hw' : m.writesSet ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ c = true := hw
      simp only [hw', ite_true] at hc
      have hcons := finAll_eq_true (finAll_eq_true m.tauSetConsistent t) c
      cases hop : m.tauSetOp t c with
      | erase =>
        simp only [hop, Bool.and_eq_true] at hcons
        have hrs : m.readsSet (m.tauAct t) c = true := hcons.2
        simp only [tauApply, hw, ite_true, hop, maskSet, hrs]
        exact Nat.le_trans FinSet.card_erase_le hprev
      | clear =>
        simp [tauApply, hw, hop, FinSet.card_empty]
      | constCard k =>
        simp only [hop, decide_eq_true_eq] at hc
        simp only [tauApply, hw, ite_true, hop]
        exact Nat.le_trans (FinSet.card_ofFn_le _) hc
      | keep | insert | other => simp [hop] at hc
    · have hwf : m.writesSet (m.tauAct t) c = false := Bool.eq_false_iff.mpr hw
      simp only [tauApply, hwf, Bool.false_eq_true, ite_false]
      exact hprev

private theorem tau_action_safe_aux (s u : State V PCount PhaseCount DCount NCount SCount)
    (h : m.tauAll s u) : m.constrainedConcrete.actionSafe s u := by
  obtain ⟨t, ⟨hpg, _, _, _, _, _⟩, rfl⟩ := h
  have hv := m.view_preserved m.actObsPhaseClass m.actObsData m.actObsNat m.actObsSet m.allActObsPreserved t s hpg
  intro p
  exact Or.inr (congrArg (m.actionSub p) hv.symm)

private theorem diamond_action_safe_bwd_aux (s u t w : State V PCount PhaseCount DCount NCount SCount)
    (hsu : m.tauAll s u) (_hst : m.constrainedConcrete.next s t)
    (_huw : m.constrainedConcrete.next u w) (htw : m.tauAll t w)
    (hsafe : m.constrainedConcrete.actionSafe u w) :
    m.constrainedConcrete.actionSafe s t := by
  obtain ⟨t1, ⟨hpg1, _, _, _, _, _⟩, rfl⟩ := hsu
  obtain ⟨t2, ⟨hpg2, _, _, _, _, _⟩, rfl⟩ := htw
  have hv1 : m.actObsView (m.tauApply t1 s) = m.actObsView s :=
    m.view_preserved m.actObsPhaseClass m.actObsData m.actObsNat m.actObsSet m.allActObsPreserved t1 s hpg1
  have hv2 : m.actObsView (m.tauApply t2 t) = m.actObsView t :=
    m.view_preserved m.actObsPhaseClass m.actObsData m.actObsNat m.actObsSet m.allActObsPreserved t2 t hpg2
  intro p
  have hp := hsafe p
  change m.actionObserve p (m.actObsView (m.tauApply t1 s)) (m.actObsView (m.tauApply t2 t)) ∨
    m.actionSub p (m.actObsView (m.tauApply t1 s)) = m.actionSub p (m.actObsView (m.tauApply t2 t)) at hp
  rw [hv1, hv2] at hp
  exact hp

private theorem guardPhase_reads (a : Fin ActCount) (i : Fin PCount) (ph : Fin PhaseCount)
    (hgp : m.guardPhase a i = some ph) : m.readsPhase a i = true := by
  have hall := finAll_eq_true m.guardReadsOk a
  simp only [Bool.and_eq_true] at hall
  have hi := finAll_eq_true hall.1.1 i
  simpa [hgp] using hi

private theorem guardNat_reads (a : Fin ActCount) (k : Fin NCount)
    (hc : (m.guardNat a k).isConstrained = true) : m.readsNat a k = true := by
  have hall := finAll_eq_true m.guardReadsOk a
  simp only [Bool.and_eq_true] at hall
  have hk := finAll_eq_true hall.1.2 k
  simpa [hc] using hk

private theorem guardSet_reads (a : Fin ActCount) (c : Fin SCount)
    (hc : (m.guardSet a c).isConstrained = true) : m.readsSet a c = true := by
  have hall := finAll_eq_true m.guardReadsOk a
  simp only [Bool.and_eq_true] at hall
  have hsc := finAll_eq_true hall.2 c
  simpa [hc] using hsc

private theorem natRange_holds_of_unconstrained (r : NatRange) (h : r.isConstrained = false) (n : Nat) :
    r.holds n := by
  unfold NatRange.isConstrained at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
  unfold NatRange.holds
  rw [h.2]
  exact ⟨by omega, trivial⟩

private theorem tauEnabled_congr (t : Fin TauCount)
    (s v : State V PCount PhaseCount DCount NCount SCount)
    (hp : ∀ i, m.readsPhase (m.tauAct t) i = true → v.1 i = s.1 i)
    (hd : ∀ j, m.readsData (m.tauAct t) j = true → v.2.1 j = s.2.1 j)
    (hn : ∀ k, m.readsNat (m.tauAct t) k = true → v.2.2.1 k = s.2.2.1 k)
    (hs : ∀ c, m.readsSet (m.tauAct t) c = true → v.2.2.2 c = s.2.2.2 c)
    (h : m.tauEnabled t s) : m.tauEnabled t v := by
  have hmp : m.maskPhase (m.readsPhase (m.tauAct t)) v.1 = m.maskPhase (m.readsPhase (m.tauAct t)) s.1 := by
    funext i; unfold maskPhase; by_cases hr : m.readsPhase (m.tauAct t) i = true <;> simp [hr, hp]
  have hmd : m.maskData (m.readsData (m.tauAct t)) v.2.1 = m.maskData (m.readsData (m.tauAct t)) s.2.1 := by
    funext j; unfold maskData; by_cases hr : m.readsData (m.tauAct t) j = true <;> simp [hr, hd]
  have hmn : maskNat (m.readsNat (m.tauAct t)) v.2.2.1 = maskNat (m.readsNat (m.tauAct t)) s.2.2.1 := by
    funext k; unfold maskNat; by_cases hr : m.readsNat (m.tauAct t) k = true <;> simp [hr, hn]
  have hms : maskSet (m.readsSet (m.tauAct t)) v.2.2.2 = maskSet (m.readsSet (m.tauAct t)) s.2.2.2 := by
    funext c; unfold maskSet; by_cases hr : m.readsSet (m.tauAct t) c = true <;> simp [hr, hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i ph hgp
    rw [hp i (m.guardPhase_reads (m.tauAct t) i ph hgp)]
    exact h.1 i ph hgp
  · intro k
    cases hc : (m.guardNat (m.tauAct t) k).isConstrained
    · exact natRange_holds_of_unconstrained _ hc _
    · rw [hn k (m.guardNat_reads (m.tauAct t) k hc)]
      exact h.2.1 k
  · intro c
    cases hc : (m.guardSet (m.tauAct t) c).isConstrained
    · exact natRange_holds_of_unconstrained _ hc _
    · rw [hs c (m.guardSet_reads (m.tauAct t) c hc)]
      exact h.2.2.1 c
  · intro k htier
    have hcons := finAll_eq_true (finAll_eq_true m.tauNatConsistent t) k
    have hgk := h.2.2.2.1 k htier
    cases hmk : m.natMeasureKind k <;> cases hop : m.tauNatOp t k
    all_goals try exact trivial
    · simp only [hop, Bool.and_eq_true] at hcons
      rw [hn k hcons.2]
      simpa [hmk, hop] using hgk
    · simp only [hop, Bool.and_eq_true] at hcons
      rw [hn k hcons.2]
      simpa [hmk, hop] using hgk
  · dsimp only [tauSetGuard]
    rw [hmp, hmd, hmn, hms]
    exact h.2.2.2.2.1
  · rw [hmp, hmd, hmn, hms]
    exact h.2.2.2.2.2

private theorem diamond_aux (s u v : State V PCount PhaseCount DCount NCount SCount)
    (hsu : m.tauAll s u) (hsv : m.concrete.next s v) :
    (v = u) ∨ (∃ w, m.concrete.next u w ∧ m.tauAll v w) := by
  obtain ⟨t, htStep, hu_eq⟩ := hsu
  subst hu_eq
  obtain ⟨a, haStep⟩ := hsv
  have hcomm := finAll_eq_true (finAll_eq_true m.allCommute t) a
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcomm
  rcases hcomm with (((heq | hmutexP) | hmutexN) | hmutexS) | hdisj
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
    obtain ⟨i, hi⟩ := finAny_eq_true hmutexP
    have haGuard : m.phaseGuardHolds a s.1 := by
      unfold actionStep at haStep
      split at haStep
      · exact haStep.1.1
      · obtain ⟨_, hg, _, _, _, _⟩ := haStep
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
  · exfalso
    obtain ⟨k, hk⟩ := finAny_eq_true hmutexN
    have haGuard : m.natGuardHolds a s.2.2.1 := by
      unfold actionStep at haStep
      split at haStep
      · exact haStep.1.2.1
      · obtain ⟨_, _, hg, _, _, _⟩ := haStep
        exact hg
    exact NatRange.not_both hk (htStep.2.1 k) (haGuard k)
  · exfalso
    obtain ⟨c, hc⟩ := finAny_eq_true hmutexS
    have haGuard : m.setGuardHolds a s.2.2.2 := by
      unfold actionStep at haStep
      split at haStep
      · exact haStep.1.2.2.1
      · obtain ⟨_, _, _, hg, _, _⟩ := haStep
        exact hg
    exact NatRange.not_both hc (htStep.2.2.1 c) (haGuard c)
  · right
    simp only [Bool.and_eq_true] at hdisj
    obtain ⟨⟨⟨hPDisj, hDDisj⟩, hNDisj⟩, hSDisj⟩ := hdisj
    have hP_wr : ∀ i, m.writesPhase (m.tauAct t) i = true → m.readsPhase a i = false := by
      intro i hw; have hi := finAll_eq_true hPDisj i
      have hw' : m.writesPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hi; exact hi.1.1
    have hP_ww : ∀ i, m.writesPhase (m.tauAct t) i = true → m.writesPhase a i = false := by
      intro i hw; have hi := finAll_eq_true hPDisj i
      have hw' : m.writesPhase ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ i = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hi; exact hi.1.2
    have hP_rw : ∀ i, m.writesPhase a i = true → m.readsPhase (m.tauAct t) i = false := by
      intro i hw; have hi := finAll_eq_true hPDisj i
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw, Bool.true_and] at hi; exact hi.2
    have hD_wr : ∀ j, m.writesData (m.tauAct t) j = true → m.readsData a j = false := by
      intro j hw; have hj := finAll_eq_true hDDisj j
      have hw' : m.writesData ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ j = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hj; exact hj.1.1
    have hD_ww : ∀ j, m.writesData (m.tauAct t) j = true → m.writesData a j = false := by
      intro j hw; have hj := finAll_eq_true hDDisj j
      have hw' : m.writesData ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ j = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hj; exact hj.1.2
    have hD_rw : ∀ j, m.writesData a j = true → m.readsData (m.tauAct t) j = false := by
      intro j hw; have hj := finAll_eq_true hDDisj j
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw, Bool.true_and] at hj; exact hj.2
    have hN_wr : ∀ k, m.writesNat (m.tauAct t) k = true → m.readsNat a k = false := by
      intro k hw; have hk := finAll_eq_true hNDisj k
      have hw' : m.writesNat ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ k = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hk; exact hk.1.1
    have hN_ww : ∀ k, m.writesNat (m.tauAct t) k = true → m.writesNat a k = false := by
      intro k hw; have hk := finAll_eq_true hNDisj k
      have hw' : m.writesNat ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ k = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hk; exact hk.1.2
    have hN_rw : ∀ k, m.writesNat a k = true → m.readsNat (m.tauAct t) k = false := by
      intro k hw; have hk := finAll_eq_true hNDisj k
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw, Bool.true_and] at hk; exact hk.2
    have hS_wr : ∀ c, m.writesSet (m.tauAct t) c = true → m.readsSet a c = false := by
      intro c hw; have hc := finAll_eq_true hSDisj c
      have hw' : m.writesSet ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ c = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hc; exact hc.1.1
    have hS_ww : ∀ c, m.writesSet (m.tauAct t) c = true → m.writesSet a c = false := by
      intro c hw; have hc := finAll_eq_true hSDisj c
      have hw' : m.writesSet ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ c = true := hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw', Bool.true_and] at hc; exact hc.1.2
    have hS_rw : ∀ c, m.writesSet a c = true → m.readsSet (m.tauAct t) c = false := by
      intro c hw; have hc := finAll_eq_true hSDisj c
      simp only [Bool.and_eq_true, Bool.not_eq_true', hw, Bool.true_and] at hc; exact hc.2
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
    have hu_rset : ∀ c, m.readsSet a c = true → (m.tauApply t s).2.2.2 c = s.2.2.2 c := by
      intro c hr
      have hnw : m.writesSet (m.tauAct t) c = false := by
        cases h : m.writesSet (m.tauAct t) c
        · rfl
        · exfalso; have := hS_wr c h; rw [hr] at this; cases this
      simp [tauApply, hnw]
    have hu_mp : m.maskPhase (m.readsPhase a) (m.tauApply t s).1 = m.maskPhase (m.readsPhase a) s.1 := by
      funext i; unfold maskPhase; by_cases hr : m.readsPhase a i = true <;> simp [hr, hu_rphase]
    have hu_md : m.maskData (m.readsData a) (m.tauApply t s).2.1 = m.maskData (m.readsData a) s.2.1 := by
      funext j; unfold maskData; by_cases hr : m.readsData a j = true <;> simp [hr, hu_rdata]
    have hu_mn : maskNat (m.readsNat a) (m.tauApply t s).2.2.1 = maskNat (m.readsNat a) s.2.2.1 := by
      funext k; unfold maskNat; by_cases hr : m.readsNat a k = true <;> simp [hr, hu_rnat]
    have hu_ms : maskSet (m.readsSet a) (m.tauApply t s).2.2.2 = maskSet (m.readsSet a) s.2.2.2 := by
      funext c; unfold maskSet; by_cases hr : m.readsSet a c = true <;> simp [hr, hu_rset]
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
    have hv_eq_set : ∀ c, m.writesSet a c = false → v.2.2.2 c = s.2.2.2 c := by
      intro c hnw; unfold actionStep at haStep; split at haStep
      · obtain ⟨_, rfl⟩ := haStep; simp [tauApply, tauAct, hnw]
      · obtain ⟨_, _, _, _, _, rfl⟩ := haStep; simp [hnw]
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
    have hv_rset : ∀ c, m.readsSet (m.tauAct t) c = true → v.2.2.2 c = s.2.2.2 c := by
      intro c hr
      have hnw : m.writesSet a c = false := by
        cases h : m.writesSet a c
        · rfl
        · exfalso; have := hS_rw c h; rw [hr] at this; cases this
      exact hv_eq_set c hnw
    have hv_mp : m.maskPhase (m.readsPhase (m.tauAct t)) v.1 = m.maskPhase (m.readsPhase (m.tauAct t)) s.1 := by
      funext i; unfold maskPhase; by_cases hr : m.readsPhase (m.tauAct t) i = true <;> simp [hr, hv_rphase]
    have hv_md : m.maskData (m.readsData (m.tauAct t)) v.2.1 = m.maskData (m.readsData (m.tauAct t)) s.2.1 := by
      funext j; unfold maskData; by_cases hr : m.readsData (m.tauAct t) j = true <;> simp [hr, hv_rdata]
    have hv_mn : maskNat (m.readsNat (m.tauAct t)) v.2.2.1 = maskNat (m.readsNat (m.tauAct t)) s.2.2.1 := by
      funext k; unfold maskNat; by_cases hr : m.readsNat (m.tauAct t) k = true <;> simp [hr, hv_rnat]
    have hv_ms : maskSet (m.readsSet (m.tauAct t)) v.2.2.2 = maskSet (m.readsSet (m.tauAct t)) s.2.2.2 := by
      funext c; unfold maskSet; by_cases hr : m.readsSet (m.tauAct t) c = true <;> simp [hr, hv_rset]
    have ht_en_v : m.tauEnabled t v :=
      m.tauEnabled_congr t s v hv_rphase hv_rdata hv_rnat hv_rset htStep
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
            (fun c hr => hu_rset c (by simpa [hta2_eq] using hr))
            h2en
        · apply Prod.ext
          · funext i
            have h1 : (m.tauApply t v).1 i =
                if m.writesPhase (m.tauAct t) i = true then
                  (m.tauPhaseExpr t i).eval (fun cid => m.tauCond t cid
                    (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                    (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                    (maskNat (m.readsNat (m.tauAct t)) v.2.2.1)
                    (maskSet (m.readsSet (m.tauAct t)) v.2.2.2))
                else v.1 i := rfl
            have h2 : (m.tauApply ⟨a.val, hlt⟩ (m.tauApply t s)).1 i =
                if m.writesPhase (m.tauAct ⟨a.val, hlt⟩) i = true then
                  (m.tauPhaseExpr ⟨a.val, hlt⟩ i).eval (fun cid => m.tauCond ⟨a.val, hlt⟩ cid
                    (m.maskPhase (m.readsPhase (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).1)
                    (m.maskData (m.readsData (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.1)
                    (maskNat (m.readsNat (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.1)
                    (maskSet (m.readsSet (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.2))
                else (m.tauApply t s).1 i := rfl
            rw [h1, h2, hta2_eq, hu_mp, hu_md, hu_mn, hu_ms, hv_mp, hv_md, hv_mn, hv_ms]
            by_cases hwt : m.writesPhase (m.tauAct t) i = true
            · have hwa : m.writesPhase a i = false := hP_ww i hwt
              simp [hwt, hwa, tauApply]
            · have hwtf : m.writesPhase (m.tauAct t) i = false := Bool.eq_false_iff.mpr hwt
              rw [hv_def]
              simp only [hwtf, Bool.false_eq_true, ite_false, tauApply, hta2_eq]
          · apply Prod.ext
            · funext j
              have h1 : (m.tauApply t v).2.1 j =
                  if m.writesData (m.tauAct t) j = true then
                    m.tauData t
                      (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                      (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                      (maskNat (m.readsNat (m.tauAct t)) v.2.2.1)
                      (maskSet (m.readsSet (m.tauAct t)) v.2.2.2) j
                  else v.2.1 j := rfl
              have h2 : (m.tauApply ⟨a.val, hlt⟩ (m.tauApply t s)).2.1 j =
                  if m.writesData (m.tauAct ⟨a.val, hlt⟩) j = true then
                    m.tauData ⟨a.val, hlt⟩
                      (m.maskPhase (m.readsPhase (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).1)
                      (m.maskData (m.readsData (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.1)
                      (maskNat (m.readsNat (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.1)
                      (maskSet (m.readsSet (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.2) j
                  else (m.tauApply t s).2.1 j := rfl
              rw [h1, h2, hta2_eq, hu_mp, hu_md, hu_mn, hu_ms, hv_mp, hv_md, hv_mn, hv_ms]
              by_cases hwt : m.writesData (m.tauAct t) j = true
              · have hwa : m.writesData a j = false := hD_ww j hwt
                simp [hwt, hwa, tauApply]
              · have hwtf : m.writesData (m.tauAct t) j = false := Bool.eq_false_iff.mpr hwt
                rw [hv_def]
                simp only [hwtf, Bool.false_eq_true, ite_false, tauApply, hta2_eq]
            · apply Prod.ext
              · funext k
                have h1 : (m.tauApply t v).2.2.1 k =
                    if m.writesNat (m.tauAct t) k = true then
                      match m.tauNatOp t k with
                      | .keep => v.2.2.1 k
                      | .dec d => maskNat (m.readsNat (m.tauAct t)) v.2.2.1 k - d
                      | .inc d => maskNat (m.readsNat (m.tauAct t)) v.2.2.1 k + d
                      | .setConst val => val
                      | .other => m.tauNatOther t
                        (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                        (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                        (maskNat (m.readsNat (m.tauAct t)) v.2.2.1)
                        (maskSet (m.readsSet (m.tauAct t)) v.2.2.2) k
                    else v.2.2.1 k := rfl
                have h2 : (m.tauApply ⟨a.val, hlt⟩ (m.tauApply t s)).2.2.1 k =
                    if m.writesNat (m.tauAct ⟨a.val, hlt⟩) k = true then
                      match m.tauNatOp ⟨a.val, hlt⟩ k with
                      | .keep => (m.tauApply t s).2.2.1 k
                      | .dec d => maskNat (m.readsNat (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.1 k - d
                      | .inc d => maskNat (m.readsNat (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.1 k + d
                      | .setConst val => val
                      | .other => m.tauNatOther ⟨a.val, hlt⟩
                        (m.maskPhase (m.readsPhase (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).1)
                        (m.maskData (m.readsData (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.1)
                        (maskNat (m.readsNat (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.1)
                        (maskSet (m.readsSet (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.2) k
                    else (m.tauApply t s).2.2.1 k := rfl
                rw [h1, h2, hta2_eq, hu_mp, hu_md, hu_mn, hu_ms, hv_mp, hv_md, hv_mn, hv_ms]
                by_cases hwt : m.writesNat (m.tauAct t) k = true
                · have hwa : m.writesNat a k = false := hN_ww k hwt
                  have hvk : v.2.2.1 k = s.2.2.1 k := hv_eq_nat k hwa
                  simp [hwt, hwa, hvk, tauApply]
                · have hwtf : m.writesNat (m.tauAct t) k = false := Bool.eq_false_iff.mpr hwt
                  rw [hv_def]
                  simp only [hwtf, Bool.false_eq_true, ite_false, tauApply, hta2_eq]
              · funext c
                have h1 : (m.tauApply t v).2.2.2 c =
                    if m.writesSet (m.tauAct t) c = true then
                      match m.tauSetOp t c with
                      | .keep => v.2.2.2 c
                      | .erase => FinSet.erase (m.tauSetElem t
                        (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                        (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                        (maskNat (m.readsNat (m.tauAct t)) v.2.2.1)
                        (maskSet (m.readsSet (m.tauAct t)) v.2.2.2) c) (maskSet (m.readsSet (m.tauAct t)) v.2.2.2 c)
                      | .clear => FinSet.empty
                      | .insert => FinSet.insert (m.tauSetElem t
                        (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                        (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                        (maskNat (m.readsNat (m.tauAct t)) v.2.2.1)
                        (maskSet (m.readsSet (m.tauAct t)) v.2.2.2) c) (maskSet (m.readsSet (m.tauAct t)) v.2.2.2 c)
                      | .constCard k => FinSet.ofFn (m.tauSetConst t
                        (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                        (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                        (maskNat (m.readsNat (m.tauAct t)) v.2.2.1)
                        (maskSet (m.readsSet (m.tauAct t)) v.2.2.2) c k)
                      | .other => m.tauSetOther t
                        (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                        (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                        (maskNat (m.readsNat (m.tauAct t)) v.2.2.1)
                        (maskSet (m.readsSet (m.tauAct t)) v.2.2.2) c
                    else v.2.2.2 c := rfl
                have h2 : (m.tauApply ⟨a.val, hlt⟩ (m.tauApply t s)).2.2.2 c =
                    if m.writesSet (m.tauAct ⟨a.val, hlt⟩) c = true then
                      match m.tauSetOp ⟨a.val, hlt⟩ c with
                      | .keep => (m.tauApply t s).2.2.2 c
                      | .erase => FinSet.erase (m.tauSetElem ⟨a.val, hlt⟩
                        (m.maskPhase (m.readsPhase (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).1)
                        (m.maskData (m.readsData (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.1)
                        (maskNat (m.readsNat (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.1)
                        (maskSet (m.readsSet (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.2) c)
                        (maskSet (m.readsSet (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.2 c)
                      | .clear => FinSet.empty
                      | .insert => FinSet.insert (m.tauSetElem ⟨a.val, hlt⟩
                        (m.maskPhase (m.readsPhase (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).1)
                        (m.maskData (m.readsData (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.1)
                        (maskNat (m.readsNat (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.1)
                        (maskSet (m.readsSet (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.2) c)
                        (maskSet (m.readsSet (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.2 c)
                      | .constCard k => FinSet.ofFn (m.tauSetConst ⟨a.val, hlt⟩
                        (m.maskPhase (m.readsPhase (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).1)
                        (m.maskData (m.readsData (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.1)
                        (maskNat (m.readsNat (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.1)
                        (maskSet (m.readsSet (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.2) c k)
                      | .other => m.tauSetOther ⟨a.val, hlt⟩
                        (m.maskPhase (m.readsPhase (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).1)
                        (m.maskData (m.readsData (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.1)
                        (maskNat (m.readsNat (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.1)
                        (maskSet (m.readsSet (m.tauAct ⟨a.val, hlt⟩)) (m.tauApply t s).2.2.2) c
                    else (m.tauApply t s).2.2.2 c := rfl
                rw [h1, h2, hta2_eq, hu_mp, hu_md, hu_mn, hu_ms, hv_mp, hv_md, hv_mn, hv_ms]
                by_cases hwt : m.writesSet (m.tauAct t) c = true
                · have hwa : m.writesSet a c = false := hS_ww c hwt
                  have hvc : v.2.2.2 c = s.2.2.2 c := hv_eq_set c hwa
                  simp [hwt, hwa, hvc, tauApply]
                · have hwtf : m.writesSet (m.tauAct t) c = false := Bool.eq_false_iff.mpr hwt
                  rw [hv_def]
                  simp only [hwtf, Bool.false_eq_true, ite_false, tauApply, hta2_eq]
      · rename_i h'
        exact False.elim (h' hlt)
    · rename_i hnlt
      split
      · rename_i h'
        exact False.elim (hnlt h')
      · obtain ⟨w, hpgA, hngA, hsgA, hguardA, hv_def⟩ := haStep
        refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
        · intro i ph hgp
          have hr : m.readsPhase a i = true := m.guardPhase_reads a i ph hgp
          have hnw : m.writesPhase (m.tauAct t) i = false := by
            cases h : m.writesPhase (m.tauAct t) i
            · rfl
            · exfalso; have := hP_wr i h; rw [hr] at this; cases this
          simp only [tauApply, hnw, Bool.false_eq_true, ite_false]
          exact hpgA i ph hgp
        · intro k
          cases hc : (m.guardNat a k).isConstrained
          · exact natRange_holds_of_unconstrained _ hc _
          · rw [hu_rnat k (m.guardNat_reads a k hc)]
            exact hngA k
        · intro c
          cases hc : (m.guardSet a c).isConstrained
          · exact natRange_holds_of_unconstrained _ hc _
          · rw [hu_rset c (m.guardSet_reads a c hc)]
            exact hsgA c
        · rw [hu_mp, hu_md, hu_mn, hu_ms]
          exact hguardA
        · apply Prod.ext
          · funext i
            have h1 : (m.tauApply t v).1 i =
                if m.writesPhase (m.tauAct t) i = true then
                  (m.tauPhaseExpr t i).eval (fun cid => m.tauCond t cid
                    (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                    (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                    (maskNat (m.readsNat (m.tauAct t)) v.2.2.1)
                    (maskSet (m.readsSet (m.tauAct t)) v.2.2.2))
                else v.1 i := rfl
            rw [h1, hu_mp, hu_md, hu_mn, hu_ms, hv_mp, hv_md, hv_mn, hv_ms]
            by_cases hwt : m.writesPhase (m.tauAct t) i = true
            · have hwa : m.writesPhase a i = false := hP_ww i hwt
              simp [hwt, hwa, tauApply]
            · have hwtf : m.writesPhase (m.tauAct t) i = false := Bool.eq_false_iff.mpr hwt
              rw [hv_def]
              simp [hwtf, tauApply]
          · apply Prod.ext
            · funext j
              have h1 : (m.tauApply t v).2.1 j =
                  if m.writesData (m.tauAct t) j = true then
                    m.tauData t
                      (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                      (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                      (maskNat (m.readsNat (m.tauAct t)) v.2.2.1)
                      (maskSet (m.readsSet (m.tauAct t)) v.2.2.2) j
                  else v.2.1 j := rfl
              rw [h1, hu_mp, hu_md, hu_mn, hu_ms, hv_mp, hv_md, hv_mn, hv_ms]
              by_cases hwt : m.writesData (m.tauAct t) j = true
              · have hwa : m.writesData a j = false := hD_ww j hwt
                simp [hwt, hwa, tauApply]
              · have hwtf : m.writesData (m.tauAct t) j = false := Bool.eq_false_iff.mpr hwt
                rw [hv_def]
                simp [hwtf, tauApply]
            · apply Prod.ext
              · funext k
                have h1 : (m.tauApply t v).2.2.1 k =
                    if m.writesNat (m.tauAct t) k = true then
                      match m.tauNatOp t k with
                      | .keep => v.2.2.1 k
                      | .dec d => maskNat (m.readsNat (m.tauAct t)) v.2.2.1 k - d
                      | .inc d => maskNat (m.readsNat (m.tauAct t)) v.2.2.1 k + d
                      | .setConst val => val
                      | .other => m.tauNatOther t
                        (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                        (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                        (maskNat (m.readsNat (m.tauAct t)) v.2.2.1)
                        (maskSet (m.readsSet (m.tauAct t)) v.2.2.2) k
                    else v.2.2.1 k := rfl
                rw [h1, hu_mp, hu_md, hu_mn, hu_ms, hv_mp, hv_md, hv_mn, hv_ms]
                by_cases hwt : m.writesNat (m.tauAct t) k = true
                · have hwa : m.writesNat a k = false := hN_ww k hwt
                  have hvk : v.2.2.1 k = s.2.2.1 k := hv_eq_nat k hwa
                  simp [hwt, hwa, hvk, tauApply]
                · have hwtf : m.writesNat (m.tauAct t) k = false := Bool.eq_false_iff.mpr hwt
                  rw [hv_def]
                  simp [hwtf, tauApply]
              · funext c
                have h1 : (m.tauApply t v).2.2.2 c =
                    if m.writesSet (m.tauAct t) c = true then
                      match m.tauSetOp t c with
                      | .keep => v.2.2.2 c
                      | .erase => FinSet.erase (m.tauSetElem t
                        (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                        (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                        (maskNat (m.readsNat (m.tauAct t)) v.2.2.1)
                        (maskSet (m.readsSet (m.tauAct t)) v.2.2.2) c) (maskSet (m.readsSet (m.tauAct t)) v.2.2.2 c)
                      | .clear => FinSet.empty
                      | .insert => FinSet.insert (m.tauSetElem t
                        (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                        (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                        (maskNat (m.readsNat (m.tauAct t)) v.2.2.1)
                        (maskSet (m.readsSet (m.tauAct t)) v.2.2.2) c) (maskSet (m.readsSet (m.tauAct t)) v.2.2.2 c)
                      | .constCard k => FinSet.ofFn (m.tauSetConst t
                        (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                        (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                        (maskNat (m.readsNat (m.tauAct t)) v.2.2.1)
                        (maskSet (m.readsSet (m.tauAct t)) v.2.2.2) c k)
                      | .other => m.tauSetOther t
                        (m.maskPhase (m.readsPhase (m.tauAct t)) v.1)
                        (m.maskData (m.readsData (m.tauAct t)) v.2.1)
                        (maskNat (m.readsNat (m.tauAct t)) v.2.2.1)
                        (maskSet (m.readsSet (m.tauAct t)) v.2.2.2) c
                    else v.2.2.2 c := rfl
                rw [h1, hu_mp, hu_md, hu_mn, hu_ms, hv_mp, hv_md, hv_mn, hv_ms]
                by_cases hwt : m.writesSet (m.tauAct t) c = true
                · have hwa : m.writesSet a c = false := hS_ww c hwt
                  have hvc : v.2.2.2 c = s.2.2.2 c := hv_eq_set c hwa
                  simp [hwt, hwa, hvc, tauApply]
                · have hwtf : m.writesSet (m.tauAct t) c = false := Bool.eq_false_iff.mpr hwt
                  rw [hv_def]
                  simp [hwtf, tauApply]

theorem certificate : ConfluenceCert m.concrete m.tauAll m.tauPrio LexTuple.lt m.measure :=
  ⟨LexTuple.wf TierCount, m.tauPrio_sub_aux, m.tau_sub_aux, m.tau_det_aux, m.tau_wf_aux, m.diamond_aux, m.tau_safe_bwd_aux⟩

theorem constrained_certificate :
    ConstrainedConfluenceCert m.constrainedConcrete m.tauAll m.tauPrio LexTuple.lt m.measure :=
  ⟨m.certificate, m.tau_constraint_fwd_aux, fun _ _ _ => trivial,
   fun _ _ _ _ _ _ _ _ _ => trivial, m.tau_action_safe_aux, m.diamond_action_safe_bwd_aux⟩

theorem optimization_correct :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ s, Reachable m.reduced s → m.reduced.safe s) :=
  confluence_safety_iff m.certificate

theorem specification_correct :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ s, Reachable (withStuttering m.reduced) s → m.reduced.safe s) :=
  confluence_specification_iff m.certificate

theorem counterexample_lifts {s : State V PCount PhaseCount DCount NCount SCount}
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

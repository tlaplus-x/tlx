/- Certified sequential composition of well-founded tau-confluence prioritization
(`ConfluenceCertificate.lean`) with equivariant / constant-stabilizing subgroup
symmetry (`EquivSymCertificate.lean`, `OrbitQuotient.lean`,
`SubgroupSymCertificate.lean`) over one shared concrete transition system.

First, `confluence_on_orbit_quotient` lifts any equivariant `ConfluenceCert`
onto an `EquivRule.OrbitQuotient` for ANY orbit-representative selector `rep`
(matching runtime canonicalization + index-ordered `tau` prioritization without
requiring `tauPrio` itself to be `G`-equivariant).

Second, `ConfluenceSymRule.Model` instantiates `ConfluenceRule.SlotModel` with
`V = EquivRule.Val sizes A`, `W = SlotState`, and explicit `EquivRule` ASTs for
`Init`, `Inv`, `tauGuard`, `tauCond`, `tauData`, `tauNatOther`, and sibling
actions, proving `OrbitQuotient`, `tauAll_rename`, and `measure_rename` from
kernel-checked (`by decide`) generator-invariance tables with zero unproved
bridge premises. -/
set_option autoImplicit false
namespace TlxOptimization.ConfluenceSymRule
open TlxOptimization EquivRule SubgroupSymRule ConfluenceRule
noncomputable section

/- ---------------------------------------------------------------------------
   Part 1: Abstract Quotient Composition (`OrbitQuotient` then `Confluence`).
   --------------------------------------------------------------------------- -/

/-- Lifted union of confluent internal transitions on the orbit quotient. -/
def tauAllQ {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) (tauAll : S → S → Prop) :
    Quotient oq.setoid → Quotient oq.setoid → Prop :=
  fun q₁ q₂ => ∃ s u, oq.symProject s = q₁ ∧ tauAll s u ∧ oq.symProject u = q₂

/-- Prioritized deterministic tau selector on the orbit quotient, driven by any
orbit-representative selector `rep` (such as runtime's least-orbit canonicalizer). -/
def tauPrioQ {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) (tauPrio : S → S → Prop)
    (rep : Quotient oq.setoid → S) :
    Quotient oq.setoid → Quotient oq.setoid → Prop :=
  fun q₁ q₂ => ∃ u, tauPrio (rep q₁) u ∧ oq.symProject u = q₂

/-- Orbit-invariant well-founded measure lifted onto the orbit quotient. -/
def measureQ {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S) (measure : S → Nat)
    (hMeasure : ∀ p, oq.subgroup.mem p → ∀ s, measure (oq.rename p s) = measure s) :
    Quotient oq.setoid → Nat :=
  Quotient.lift measure (by
    rintro a b ⟨p, hp, rfl⟩
    exact (hMeasure p hp a).symm)

theorem confluence_on_orbit_quotient {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S)
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConfluenceCert oq.system.toSystem tauAll tauPrio measure)
    (hTauAll : ∀ p, oq.subgroup.mem p → ∀ s u, tauAll s u → tauAll (oq.rename p s) (oq.rename p u))
    (hMeasure : ∀ p, oq.subgroup.mem p → ∀ s, measure (oq.rename p s) = measure s)
    (rep : Quotient oq.setoid → S)
    (hrep : ∀ q, oq.symProject (rep q) = q) :
    ConfluenceCert oq.reduced (tauAllQ oq tauAll) (tauPrioQ oq tauPrio rep) (measureQ oq measure hMeasure) where
  tauPrio_sub := by
    rintro q₁ q₂ ⟨u, htp, hqu⟩
    exact ⟨rep q₁, u, hrep q₁, cc.tauPrio_sub _ _ htp, hqu⟩
  tau_sub := by
    rintro q₁ q₂ ⟨s, u, hqs, hta, hqu⟩
    exact ⟨s, u, hqs, cc.tau_sub _ _ hta, hqu⟩
  tau_det := by
    rintro q₁ r₁ r₂ ⟨u₁, h1, hr1⟩ ⟨u₂, h2, hr2⟩
    have heq : u₁ = u₂ := cc.tau_det (rep q₁) u₁ u₂ h1 h2
    rw [← hr1, ← hr2, heq]
  tau_wf := by
    rintro q₁ q₂ ⟨s, u, rfl, hta, rfl⟩
    exact cc.tau_wf s u hta
  diamond := by
    rintro q₁ q_u q_t ⟨s₁, u, hs₁, hta, hu⟩ ⟨s₂, t, hs₂, hnext, ht⟩
    have hsame : oq.symProject s₁ = oq.symProject s₂ := hs₁.trans hs₂.symm
    obtain ⟨p, hp, hps₁⟩ := Quotient.exact hsame
    have hta' : tauAll s₂ (oq.rename p u) := by
      have h := hTauAll p hp s₁ u hta
      rwa [hps₁] at h
    rcases cc.diamond s₂ (oq.rename p u) t hta' hnext with rfl | ⟨w, huw, htw⟩
    · left
      rw [← ht, oq.symProject_rename hp u, hu]
    · right
      refine ⟨oq.symProject w, ?_, ?_⟩
      · exact ⟨oq.rename p u, w, (oq.symProject_rename hp u).trans hu, huw, rfl⟩
      · exact ⟨t, w, ht, htw, rfl⟩
  tau_safe_bwd := by
    rintro q₁ q₂ ⟨s, u, rfl, hta, rfl⟩ hsafe
    exact cc.tau_safe_bwd s u hta hsafe

theorem composed_safety_iff {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S)
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConfluenceCert oq.system.toSystem tauAll tauPrio measure)
    (hTauAll : ∀ p, oq.subgroup.mem p → ∀ s u, tauAll s u → tauAll (oq.rename p s) (oq.rename p u))
    (hMeasure : ∀ p, oq.subgroup.mem p → ∀ s, measure (oq.rename p s) = measure s)
    (rep : Quotient oq.setoid → S)
    (hrep : ∀ q, oq.symProject (rep q) = q) :
    (∀ s, Reachable oq.system.toSystem s → oq.system.toSystem.safe s) ↔
    (∀ q, Reachable (ConfluenceRule.reduced oq.reduced (tauPrioQ oq tauPrio rep)) q →
      (ConfluenceRule.reduced oq.reduced (tauPrioQ oq tauPrio rep)).safe q) :=
  oq.optimization_correct.trans
    (confluence_safety_iff (confluence_on_orbit_quotient oq cc hTauAll hMeasure rep hrep))

theorem composed_specification_iff {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S)
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConfluenceCert oq.system.toSystem tauAll tauPrio measure)
    (hTauAll : ∀ p, oq.subgroup.mem p → ∀ s u, tauAll s u → tauAll (oq.rename p s) (oq.rename p u))
    (hMeasure : ∀ p, oq.subgroup.mem p → ∀ s, measure (oq.rename p s) = measure s)
    (rep : Quotient oq.setoid → S)
    (hrep : ∀ q, oq.symProject (rep q) = q) :
    (∀ s, Reachable (withStuttering oq.system.toSystem) s → oq.system.toSystem.safe s) ↔
    (∀ q, Reachable (withStuttering (ConfluenceRule.reduced oq.reduced (tauPrioQ oq tauPrio rep))) q →
      (ConfluenceRule.reduced oq.reduced (tauPrioQ oq tauPrio rep)).safe q) :=
  oq.specification_correct.trans
    (confluence_specification_iff (confluence_on_orbit_quotient oq cc hTauAll hMeasure rep hrep))

theorem composed_counterexample_lifts {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S)
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConfluenceCert oq.system.toSystem tauAll tauPrio measure)
    (hTauAll : ∀ p, oq.subgroup.mem p → ∀ s u, tauAll s u → tauAll (oq.rename p s) (oq.rename p u))
    (hMeasure : ∀ p, oq.subgroup.mem p → ∀ s, measure (oq.rename p s) = measure s)
    (rep : Quotient oq.setoid → S)
    (hrep : ∀ q, oq.symProject (rep q) = q)
    {q : Quotient oq.setoid}
    (hq : Reachable (ConfluenceRule.reduced oq.reduced (tauPrioQ oq tauPrio rep)) q)
    (bad : ¬ (ConfluenceRule.reduced oq.reduced (tauPrioQ oq tauPrio rep)).safe q) :
    ∃ s, Reachable oq.system.toSystem s ∧ oq.symProject s = q ∧ ¬ oq.system.toSystem.safe s := by
  have ⟨hr, hbad⟩ :=
    confluence_counterexample_lifts (confluence_on_orbit_quotient oq cc hTauAll hMeasure rep hrep) hq bad
  exact oq.counterexample_lifts hr hbad

theorem composed_deadlock_iff {d : Nat} {sizes : Fin d → Nat} {S : Type}
    (oq : OrbitQuotient sizes S)
    {tauAll tauPrio : S → S → Prop} {measure : S → Nat}
    (cc : ConfluenceCert oq.system.toSystem tauAll tauPrio measure)
    (hTauAll : ∀ p, oq.subgroup.mem p → ∀ s u, tauAll s u → tauAll (oq.rename p s) (oq.rename p u))
    (hMeasure : ∀ p, oq.subgroup.mem p → ∀ s, measure (oq.rename p s) = measure s)
    (rep : Quotient oq.setoid → S)
    (hrep : ∀ q, oq.symProject (rep q) = q) :
    (∃ s, Reachable oq.system.toSystem s ∧ ¬ ∃ t, oq.system.toSystem.next s t) ↔
    (∃ q, Reachable (ConfluenceRule.reduced oq.reduced (tauPrioQ oq tauPrio rep)) q ∧
      ¬ ∃ r, (ConfluenceRule.reduced oq.reduced (tauPrioQ oq tauPrio rep)).next q r) := by
  have h1 : (∃ s, Reachable oq.system.toSystem s ∧ ¬ ∃ t, oq.system.toSystem.next s t) ↔
      (∃ q, Reachable oq.reduced q ∧ ¬ ∃ r, oq.reduced.next q r) := by
    constructor
    · rintro ⟨s, hs, hno⟩
      exact ⟨oq.symProject s, reachable_forward oq.symmetry_certificate hs, (oq.deadlock_preserved s).mp hno⟩
    · rintro ⟨q, hq, hno⟩
      obtain ⟨s, hs, rfl⟩ := reachable_backward oq.symmetry_certificate hq
      exact ⟨s, hs, (oq.deadlock_preserved s).mpr hno⟩
  exact h1.trans (confluence_deadlock_iff (confluence_on_orbit_quotient oq cc hTauAll hMeasure rep hrep))

/- ---------------------------------------------------------------------------
   Part 2: Finite Index Permutations & Sum-Invariance Helpers.
   --------------------------------------------------------------------------- -/

/-- Check whether `info : Fin N → Option (Nat × List (Key sizes))` assigns
unique keys and is closed under every sort-preserving permutation of every
generator `fp ∈ gens` (or all `GroupPerm`). Using explicit key-list tags
supports 0, 1, 2, or more symmetric key parameters uniformly. -/
def keyListRename {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) (ks : List (Key sizes)) :
    List (Key sizes) :=
  ks.map p.toFun

theorem keyListRename_identity {d : Nat} {sizes : Fin d → Nat} (ks : List (Key sizes)) :
    keyListRename GroupPerm.identity ks = ks := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    cases k with
    | mk g i =>
      change ⟨g, i⟩ :: keyListRename GroupPerm.identity rest = ⟨g, i⟩ :: rest
      rw [ih]

theorem keyListRename_then {d : Nat} {sizes : Fin d → Nat} (p q : GroupPerm sizes) (ks : List (Key sizes)) :
    keyListRename (p.then q) ks = keyListRename q (keyListRename p ks) := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    cases k with
    | mk g i =>
      change ⟨g, (q g).toFun ((p g).toFun i)⟩ :: keyListRename (p.then q) rest =
        ⟨g, (q g).toFun ((p g).toFun i)⟩ :: keyListRename q (keyListRename p rest)
      rw [ih]

theorem keyListRename_left {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) (ks : List (Key sizes)) :
    keyListRename p.inverse (keyListRename p ks) = ks := by
  rw [← keyListRename_then, GroupPerm.then_inverse, keyListRename_identity]

/-- Permute a finite index `i : Fin N` by looking up the unique index matching
the renamed tag `(blk, keyListRename p ks)`. Fixed indices (`none`) stay fixed. -/
def permIdx {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    (info : Fin N → Option (Nat × List (Key sizes))) (p : GroupPerm sizes) (i : Fin N) : Fin N :=
  match info i with
  | none => i
  | some (blk, ks) =>
      let target := some (blk, keyListRename p ks)
      ((List.finRange N).find? (fun j => decide (info j = target))).getD i

/-- Decidable check that `info` assigns distinct `some` tags to distinct indices. -/
def infoUnique {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    (info : Fin N → Option (Nat × List (Key sizes))) : Bool :=
  finAll N (fun i =>
    match info i with
    | none => true
    | some tag => finAll N (fun j => if decide (info j = some tag) then decide (j = i) else true))

/-- Semantic closure predicate on `p : GroupPerm sizes` for an index table `info`. -/
def InfoClosed {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    (info : Fin N → Option (Nat × List (Key sizes))) (p : GroupPerm sizes) : Prop :=
  ∀ i : Fin N, ∀ blk ks, info i = some (blk, ks) →
    (∃ j : Fin N, info j = some (blk, keyListRename p ks)) ∧
    (∃ j : Fin N, info j = some (blk, keyListRename p.inverse ks))

/-- Decidable check that every symmetric key block in `info` (of arity 1)
contains all elements of its sort, making `InfoClosed info p` hold for EVERY
`p : GroupPerm sizes`. -/
def infoAllSortKeys {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    (info : Fin N → Option (Nat × List (Key sizes))) : Bool :=
  finAll N (fun i =>
    match info i with
    | none => true
    | some (blk, [⟨g, _⟩]) =>
        finAll (sizes g) (fun idx' =>
          finAny N (fun j => decide (info j = some (blk, [⟨g, idx'⟩]))))
    | some (_, []) => true
    | some _ => false)

theorem infoAllSortKeys_closed {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    {info : Fin N → Option (Nat × List (Key sizes))}
    (h : infoAllSortKeys info = true) (p : GroupPerm sizes) : InfoClosed info p := by
  intro i blk ks hi
  have h1 := finAll_eq_true h i
  rw [hi] at h1
  cases ks with
  | nil =>
    exact ⟨⟨i, by simpa [keyListRename] using hi⟩, ⟨i, by simpa [keyListRename] using hi⟩⟩
  | cons k rest =>
    cases rest with
    | nil =>
      cases k with
      | mk g idx =>
        have hfwd := finAll_eq_true h1 ((p g).toFun idx)
        have hinv := finAll_eq_true h1 ((p g).invFun idx)
        obtain ⟨j1, hj1⟩ := finAny_eq_true hfwd
        obtain ⟨j2, hj2⟩ := finAny_eq_true hinv
        exact ⟨⟨j1, of_decide_eq_true hj1⟩, ⟨j2, of_decide_eq_true hj2⟩⟩
    | cons _ _ =>
      cases h1

/-- Decidable check that `info` is closed under a finite permutation `fp` (both
forward and inverse). -/
def infoClosedByPerm {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    (info : Fin N → Option (Nat × List (Key sizes))) (p : GroupPerm sizes) : Bool :=
  finAll N (fun i =>
    match info i with
    | none => true
    | some (blk, ks) =>
        finAny N (fun j => decide (info j = some (blk, keyListRename p ks))) &&
        finAny N (fun j => decide (info j = some (blk, keyListRename p.inverse ks))))

theorem infoUnique_inj {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    {info : Fin N → Option (Nat × List (Key sizes))}
    (huniq : infoUnique info = true) {i j : Fin N} {tag : Nat × List (Key sizes)}
    (hi : info i = some tag) (hj : info j = some tag) : j = i := by
  have h1 := finAll_eq_true huniq i
  rw [hi] at h1
  have h2 := finAll_eq_true h1 j
  simp only [hj, decide_true, ↓reduceIte, decide_eq_true_eq] at h2
  exact h2

theorem infoClosedByPerm_sound {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    {info : Fin N → Option (Nat × List (Key sizes))} {p : GroupPerm sizes}
    (h : infoClosedByPerm info p = true) : InfoClosed info p := by
  intro i blk ks hi
  have h1 := finAll_eq_true h i
  rw [hi] at h1
  simp only [Bool.and_eq_true] at h1
  obtain ⟨j1, hj1⟩ := finAny_eq_true h1.1
  obtain ⟨j2, hj2⟩ := finAny_eq_true h1.2
  exact ⟨⟨j1, of_decide_eq_true hj1⟩, ⟨j2, of_decide_eq_true hj2⟩⟩

theorem permIdx_info_some {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    {info : Fin N → Option (Nat × List (Key sizes))} {p : GroupPerm sizes}
    (hclosed : InfoClosed info p) {i : Fin N} {blk : Nat} {ks : List (Key sizes)}
    (hi : info i = some (blk, ks)) :
    info (permIdx info p i) = some (blk, keyListRename p ks) := by
  obtain ⟨j0, hj0⟩ := (hclosed i blk ks hi).1
  simp only [permIdx, hi]
  cases hfind : (List.finRange N).find? (fun j => decide (info j = some (blk, keyListRename p ks))) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind j0 (List.mem_finRange j0)
    simp [hj0] at hnone
  | some j =>
    have hsome := List.find?_some hfind
    simp only [Option.getD_some]
    exact of_decide_eq_true hsome

theorem permIdx_info_none {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    {info : Fin N → Option (Nat × List (Key sizes))} {p : GroupPerm sizes}
    {i : Fin N} (hi : info i = none) :
    permIdx info p i = i := by
  unfold permIdx
  rw [hi]

theorem permIdx_eq_of_info {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    {info : Fin N → Option (Nat × List (Key sizes))} {p : GroupPerm sizes}
    (huniq : infoUnique info = true) (hclosed : InfoClosed info p)
    {i j : Fin N} {blk : Nat} {ks : List (Key sizes)}
    (hi : info i = some (blk, ks)) (hj : info j = some (blk, keyListRename p ks)) :
    permIdx info p i = j :=
  infoUnique_inj huniq hj (permIdx_info_some hclosed hi)

theorem InfoClosed.identity {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    (info : Fin N → Option (Nat × List (Key sizes))) : InfoClosed info GroupPerm.identity := by
  intro i blk ks hi
  constructor
  · exact ⟨i, by rw [keyListRename_identity]; exact hi⟩
  · exact ⟨i, by rw [show GroupPerm.identity.inverse = GroupPerm.identity from rfl, keyListRename_identity]; exact hi⟩

theorem InfoClosed.inverse {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    {info : Fin N → Option (Nat × List (Key sizes))} {p : GroupPerm sizes}
    (hp : InfoClosed info p) : InfoClosed info p.inverse := by
  intro i blk ks hi
  have h := hp i blk ks hi
  refine ⟨h.2, ?_⟩
  have hinv : p.inverse.inverse = p := GroupPerm.ext (fun _ _ => rfl)
  rw [hinv]
  exact h.1

theorem InfoClosed.then {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    {info : Fin N → Option (Nat × List (Key sizes))} {p q : GroupPerm sizes}
    (hp : InfoClosed info p) (hq : InfoClosed info q) : InfoClosed info (p.then q) := by
  intro i blk ks hi
  constructor
  · obtain ⟨j1, hj1⟩ := (hp i blk ks hi).1
    obtain ⟨j2, hj2⟩ := (hq j1 blk (keyListRename p ks) hj1).1
    exact ⟨j2, by rw [keyListRename_then]; exact hj2⟩
  · obtain ⟨j1, hj1⟩ := (hq i blk ks hi).2
    obtain ⟨j2, hj2⟩ := (hp j1 blk (keyListRename q.inverse ks) hj1).2
    refine ⟨j2, ?_⟩
    have hinv : (p.then q).inverse = q.inverse.then p.inverse := GroupPerm.ext (fun _ _ => rfl)
    rw [hinv, keyListRename_then]
    exact hj2

theorem permIdx_identity {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    {info : Fin N → Option (Nat × List (Key sizes))}
    (huniq : infoUnique info = true) (i : Fin N) :
    permIdx info GroupPerm.identity i = i := by
  cases hi : info i with
  | none => exact permIdx_info_none hi
  | some tag =>
    rcases tag with ⟨blk, ks⟩
    exact permIdx_eq_of_info huniq (InfoClosed.identity info) hi (by rw [keyListRename_identity]; exact hi)

theorem permIdx_then {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    {info : Fin N → Option (Nat × List (Key sizes))} {p q : GroupPerm sizes}
    (huniq : infoUnique info = true) (hp : InfoClosed info p) (hq : InfoClosed info q) (i : Fin N) :
    permIdx info (p.then q) i = permIdx info q (permIdx info p i) := by
  cases hi : info i with
  | none =>
    rw [permIdx_info_none hi, permIdx_info_none hi, permIdx_info_none hi]
  | some tag =>
    rcases tag with ⟨blk, ks⟩
    have h1 : info (permIdx info p i) = some (blk, keyListRename p ks) := permIdx_info_some hp hi
    have h2 : info (permIdx info q (permIdx info p i)) = some (blk, keyListRename q (keyListRename p ks)) :=
      permIdx_info_some hq h1
    rw [← keyListRename_then] at h2
    exact permIdx_eq_of_info huniq (InfoClosed.then hp hq) hi h2

theorem permIdx_left {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    {info : Fin N → Option (Nat × List (Key sizes))} {p : GroupPerm sizes}
    (huniq : infoUnique info = true) (hp : InfoClosed info p) (i : Fin N) :
    permIdx info p.inverse (permIdx info p i) = i := by
  rw [← permIdx_then huniq hp (InfoClosed.inverse hp), GroupPerm.then_inverse, permIdx_identity huniq]

theorem permIdx_right {d : Nat} {sizes : Fin d → Nat} {N : Nat}
    {info : Fin N → Option (Nat × List (Key sizes))} {p : GroupPerm sizes}
    (huniq : infoUnique info = true) (hp : InfoClosed info p) (i : Fin N) :
    permIdx info p (permIdx info p.inverse i) = i := by
  have hinv : p.inverse.then p = GroupPerm.identity := GroupPerm.ext (fun g k => (p g).right k)
  rw [← permIdx_then huniq (InfoClosed.inverse hp) hp, hinv, permIdx_identity huniq]

/-- Sum invariance under any finite bijection on `Fin N` (`foldlAdd` over `List.finRange N`). -/
private theorem foldlAdd_eq_sum_erase {α : Type} [DecidableEq α] (f : α → Nat) (xs : List α)
    (a : α) (hmem : a ∈ xs) :
    foldlAdd f xs = f a + foldlAdd f (xs.erase a) := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    simp only [foldlAdd, List.foldl_cons, Nat.zero_add] at ih ⊢
    by_cases hxa : x = a
    · subst hxa
      simp only [List.erase_cons_head]
      have hshift : ∀ base (ys : List α), ys.foldl (fun acc y => acc + f y) base = base + foldlAdd f ys := by
        intro base ys
        induction ys generalizing base with
        | nil => simp [foldlAdd]
        | cons y ys ihy =>
          simp only [foldlAdd, List.foldl_cons, Nat.zero_add]
          rw [ihy (base + f y), ihy (f y)]
          omega
      exact hshift (f x) rest
    · have hne : (x == a) = false := beq_false_of_ne hxa
      have her : (x :: rest).erase a = x :: rest.erase a := by
        simp [hne]
      rw [her]
      simp only [List.foldl_cons, Nat.zero_add]
      have hmem' : a ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hxa
        · exact h
      have hshift : ∀ base (ys : List α), ys.foldl (fun acc y => acc + f y) base = base + foldlAdd f ys := by
        intro base ys
        induction ys generalizing base with
        | nil => simp [foldlAdd]
        | cons y ys ihy =>
          simp only [foldlAdd, List.foldl_cons, Nat.zero_add]
          rw [ihy (base + f y), ihy (f y)]
          omega
      rw [hshift (f x) rest, hshift (f x) (rest.erase a)]
      have hih : foldlAdd f rest = f a + foldlAdd f (rest.erase a) := ih hmem'
      omega

private theorem mem_erase_of_nodup_aux {α : Type} [DecidableEq α] {x a : α} :
    ∀ {ys : List α}, ys.Nodup → (a ∈ ys.erase x ↔ a ≠ x ∧ a ∈ ys)
  | [], _ => by simp
  | y :: rest, hny => by
    have hy_not : y ∉ rest := (List.nodup_cons.mp hny).1
    have hnr : rest.Nodup := (List.nodup_cons.mp hny).2
    by_cases hyx : y = x
    · subst hyx
      simp only [List.erase_cons_head, List.mem_cons]
      constructor
      · intro ha
        refine ⟨?_, Or.inr ha⟩
        rintro rfl
        exact hy_not ha
      · rintro ⟨hne, rfl | ha⟩
        · exact absurd rfl hne
        · exact ha
    · have hne : (y == x) = false := beq_false_of_ne hyx
      have her : (y :: rest).erase x = y :: rest.erase x := by simp [hne]
      rw [her, List.mem_cons, List.mem_cons, mem_erase_of_nodup_aux hnr]
      constructor
      · rintro (rfl | ⟨hax, ha⟩)
        · exact ⟨hyx, Or.inl rfl⟩
        · exact ⟨hax, Or.inr ha⟩
      · rintro ⟨hax, rfl | ha⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hax, ha⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnx => by
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnx).1
    have htail : xs.Nodup := (List.nodup_cons.mp hnx).2
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hinj htail⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have hyx : y = x := hinj y x hfy
    subst hyx
    exact hx_not hy

private theorem foldlAdd_perm {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ a, a ∈ xs ↔ a ∈ ys) →
      foldlAdd f xs = foldlAdd f ys
  | [], ys, _, _, hiff => by
    cases ys with
    | nil => rfl
    | cons y _ =>
      have := (hiff y).mpr (List.mem_cons_self ..)
      cases this
  | x :: xs, ys, hnx, hny, hiff => by
    have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnx).1
    have hnx' : xs.Nodup := (List.nodup_cons.mp hnx).2
    have hx_in_ys : x ∈ ys := (hiff x).mp (List.mem_cons_self ..)
    have hshift : ∀ base (zs : List α), zs.foldl (fun acc z => acc + f z) base = base + foldlAdd f zs := by
      intro base zs
      induction zs generalizing base with
      | nil => simp [foldlAdd]
      | cons z zs ihz =>
        simp only [foldlAdd, List.foldl_cons, Nat.zero_add]
        rw [ihz (base + f z), ihz (f z)]
        omega
    have hlhs : foldlAdd f (x :: xs) = f x + foldlAdd f xs := by
      simp only [foldlAdd, List.foldl_cons, Nat.zero_add]
      exact hshift (f x) xs
    rw [hlhs, foldlAdd_eq_sum_erase f ys x hx_in_ys]
    have hny' : (ys.erase x).Nodup := List.Nodup.erase x hny
    have hiff' : ∀ a, a ∈ xs ↔ a ∈ ys.erase x := by
      intro a
      rw [mem_erase_of_nodup_aux hny]
      constructor
      · intro ha
        refine ⟨?_, (hiff a).mp (List.mem_cons_of_mem x ha)⟩
        rintro rfl
        exact hx_not_xs ha
      · rintro ⟨hne, ha⟩
        rcases List.mem_cons.mp ((hiff a).mpr ha) with rfl | h
        · exact absurd rfl hne
        · exact h
    have htail := foldlAdd_perm f hnx' hny' hiff'
    omega

theorem foldlAdd_fin_bij {N : Nat} (g : Fin N → Fin N) (ginv : Fin N → Fin N)
    (hleft : ∀ i, ginv (g i) = i) (hright : ∀ i, g (ginv i) = i)
    (f : Fin N → Nat) :
    foldlAdd (fun i => f (g i)) (List.finRange N) = foldlAdd f (List.finRange N) := by
  have hmap : foldlAdd (fun i => f (g i)) (List.finRange N) =
      foldlAdd f ((List.finRange N).map g) := by
    unfold foldlAdd
    rw [List.foldl_map]
  rw [hmap]
  refine foldlAdd_perm f ?_ (List.nodup_finRange N) ?_
  · refine nodup_map_inj ?_ (List.nodup_finRange N)
    intro a b hab
    have := congrArg ginv hab
    simpa only [hleft] using this
  · intro a
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨ginv a, hright a⟩

/- ---------------------------------------------------------------------------
   Part 3: Connected `SlotModel` + `EquivRule` / `SubgroupSymRule` Model.
   --------------------------------------------------------------------------- -/

inductive SlotKey {d : Nat} (sizes : Fin d → Nat) where
  | fixed (atomId : Nat)
  | sym (k : Key sizes)
  deriving DecidableEq

def SlotKey.rename {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) :
    SlotKey sizes → SlotKey sizes
  | .fixed a => .fixed a
  | .sym k => .sym (p.toFun k)

def SlotKey.eval {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] (ops : AtomOps A) :
    SlotKey sizes → Val sizes A
  | .fixed a => Val.atom (ops.atomVal a)
  | .sym k => Val.key k

theorem SlotKey.eval_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (p : GroupPerm sizes) (sk : SlotKey sizes) :
    (sk.rename p).eval ops = renameVal p (sk.eval ops) := by
  cases sk <;> rfl

inductive SlotRef (PCount DCount NCount : Nat) where
  | phase (i : Fin PCount)
  | data (j : Fin DCount)
  | nat (k : Fin NCount)
  deriving DecidableEq

inductive VarSlotDesc {d : Nat} (sizes : Fin d → Nat) (PCount DCount NCount : Nat) where
  | scalar (r : SlotRef PCount DCount NCount)
  | map (entries : List (SlotKey sizes × SlotRef PCount DCount NCount))

def SlotRef.perm {d : Nat} {sizes : Fin d → Nat} {PCount DCount NCount : Nat}
    (slotKeyP : Fin PCount → Option (Nat × List (Key sizes)))
    (slotKeyD : Fin DCount → Option (Nat × List (Key sizes)))
    (slotKeyN : Fin NCount → Option (Nat × List (Key sizes)))
    (p : GroupPerm sizes) : SlotRef PCount DCount NCount → SlotRef PCount DCount NCount
  | .phase i => .phase (permIdx slotKeyP p i)
  | .data j => .data (permIdx slotKeyD p j)
  | .nat k => .nat (permIdx slotKeyN p k)

/-- Extract the natural number encoded in a `Val`, defaulting to `0`. -/
def valToNat {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (v : Val sizes A) : Nat :=
  @dite _ (∃ n : Nat, v = Val.atom (HasNatAtom.natAtom n)) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => 0)

theorem valToNat_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (v : Val sizes A) :
    valToNat (renameVal p v) = valToNat v := by
  have heq : (∃ n : Nat, renameVal p v = Val.atom (HasNatAtom.natAtom n)) ↔
      (∃ n : Nat, v = Val.atom (HasNatAtom.natAtom n)) := by
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h1 := congrArg (renameVal p.inverse) hn
      rw [renameVal_inverse] at h1
      exact h1
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [hn]; rfl⟩
  unfold valToNat
  split
  · rename_i h'
    split
    · rename_i h
      have h1 : renameVal p v = Val.atom (HasNatAtom.natAtom (Classical.choose h)) :=
        congrArg (renameVal p) (Classical.choose_spec h)
      have h2 : renameVal p v = Val.atom (HasNatAtom.natAtom (Classical.choose h')) := Classical.choose_spec h'
      have hatom : HasNatAtom.natAtom (Classical.choose h) = HasNatAtom.natAtom (Classical.choose h') :=
        Val.atom_inj (h1.symm.trans h2)
      exact (HasNatAtom.natAtom_inj _ _ hatom).symm
    · rename_i h
      exact absurd (heq.mp h') h
  · rename_i h'
    split
    · rename_i h
      exact absurd (heq.mpr h) h'
    · rfl

def argsEnv {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] (ks : List (Key sizes)) :
    Env sizes A :=
  fun i => match ks[i]? with | some k => Val.key k | none => Val.err

theorem argsEnv_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (ks : List (Key sizes)) :
    argsEnv (A := A) (keyListRename p ks) = renameEnv p (argsEnv (A := A) ks) := by
  funext i
  simp only [argsEnv, keyListRename, renameEnv, List.getElem?_map]
  cases ks[i]? <;> rfl

/-- Canonical phase representative for observation equivalence class `cls` on slot `i`. -/
def obsClassRep {PCount PhaseCount : Nat} (defaultPhase : Fin PhaseCount)
    (obsPhaseClass : Fin PCount → Fin PhaseCount → Nat)
    (i : Fin PCount) (cls : Nat) : Fin PhaseCount :=
  ((List.finRange PhaseCount).find? (fun ph => decide (obsPhaseClass i ph = cls))).getD defaultPhase

/-- Connected `Confluence × Symmetry` model instantiating `SlotModel` with
`EquivRule` formulas/expressions over `SlotState`. Every equivariance and
confluence obligation is checked decidably (`by decide`) on the finite slot,
action, and generator tables. -/
structure Model (d : Nat) (sizes : Fin d → Nat)
    (VarCount PCount PhaseCount DCount NCount ActCount TauCount FamCount : Nat)
    (consts : List (ConstVal sizes)) (gens : List (FinPerm sizes))
    (A : Type) [HasNatAtom A]
    extends SlotSpec PCount PhaseCount DCount NCount ActCount TauCount where
  ops : AtomOps A
  -- Symmetry structure connecting slots, variables, actions, and generators.
  slotKeyP : Fin PCount → Option (Nat × List (Key sizes))
  slotKeyD : Fin DCount → Option (Nat × List (Key sizes))
  slotKeyN : Fin NCount → Option (Nat × List (Key sizes))
  slotBlockD : Fin DCount → Nat
  slotBlockN : Fin NCount → Nat
  phaseAtom : Fin PCount → Fin PhaseCount → Nat
  varLayout : Fin VarCount → VarSlotDesc sizes PCount DCount NCount
  actFam : Fin ActCount → Fin FamCount
  actArgs : Fin ActCount → List (Key sizes)
  -- Explicit `EquivRule` ASTs for Init, Inv, Tau, and Sibling actions.
  initForm : EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  obsForm : EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  tauGuardForm : Fin FamCount → EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  tauCondForm : Fin FamCount → Nat → EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  tauDataExpr : Fin FamCount → Nat → EquivRule.Expr d (Fin VarCount ⊕ Fin consts.length)
  tauNatOtherExpr : Fin FamCount → Nat → EquivRule.Expr d (Fin VarCount ⊕ Fin consts.length)
  actForm : Fin FamCount → EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  -- Decidable symmetry checks (`by decide`).
  generatorsValidOk : generatorsValid consts gens = true
  slotPUnique : infoUnique slotKeyP = true
  slotDUnique : infoUnique slotKeyD = true
  slotNUnique : infoUnique slotKeyN = true
  slotPFull : infoAllSortKeys slotKeyP = true
  slotDFull : infoAllSortKeys slotKeyD = true
  slotNFull : infoAllSortKeys slotKeyN = true
  actUnique : infoUnique (fun a => some ((actFam a).val, actArgs a)) = true
  genSymOk :
    gens.all (fun fp =>
      if h : fp.isValid = true then
        let p := fp.toGroupPerm h
        let actInfo : Fin ActCount → Option (Nat × List (Key sizes)) :=
          fun a => some ((actFam a).val, actArgs a)
        let pP := permIdx slotKeyP p
        let pD := permIdx slotKeyD p
        let pN := permIdx slotKeyN p
        let pA := permIdx actInfo p
        infoClosedByPerm slotKeyP p &&
        infoClosedByPerm slotKeyD p &&
        infoClosedByPerm slotKeyN p &&
        infoClosedByPerm actInfo p &&
        finAll PCount (fun i =>
          finAll PhaseCount (fun ph =>
            decide (phaseRank (pP i) ph = phaseRank i ph) &&
            decide (obsPhaseClass (pP i) ph = obsPhaseClass i ph) &&
            decide (phaseAtom (pP i) ph = phaseAtom i ph))) &&
        finAll DCount (fun j =>
          decide (obsData (pD j) = obsData j) &&
          decide (slotBlockD (pD j) = slotBlockD j)) &&
        finAll NCount (fun k =>
          decide (natMeasureKind (pN k) = natMeasureKind k) &&
          decide (obsNat (pN k) = obsNat k) &&
          decide (slotBlockN (pN k) = slotBlockN k)) &&
        finAll ActCount (fun a =>
          let a' := pA a
          decide (actFam a' = actFam a) &&
          decide (a'.val < TauCount ↔ a.val < TauCount) &&
          finAll PCount (fun i =>
            decide (readsPhase a' (pP i) = readsPhase a i) &&
            decide (writesPhase a' (pP i) = writesPhase a i) &&
            decide (guardPhase a' (pP i) = guardPhase a i)) &&
          finAll DCount (fun j =>
            decide (readsData a' (pD j) = readsData a j) &&
            decide (writesData a' (pD j) = writesData a j)) &&
          finAll NCount (fun k =>
            decide (readsNat a' (pN k) = readsNat a k) &&
            decide (writesNat a' (pN k) = writesNat a k))) &&
        finAll TauCount (fun t =>
          let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt tauLe⟩
          let a' := pA ta
          if ht' : a'.val < TauCount then
            let t' : Fin TauCount := ⟨a'.val, ht'⟩
            finAll PCount (fun i => decide (tauPhaseExpr t' (pP i) = tauPhaseExpr t i)) &&
            finAll NCount (fun k => decide (tauNatOp t' (pN k) = tauNatOp t k))
          else false) &&
        finAll VarCount (fun v =>
          match varLayout v with
          | .scalar r =>
              decide (SlotRef.perm slotKeyP slotKeyD slotKeyN p r = r)
          | .map entries =>
              entries.all (fun (sk, sr) =>
                entries.any (fun (sk', sr') =>
                  decide (sk' = sk.rename p) &&
                  decide (sr' = SlotRef.perm slotKeyP slotKeyD slotKeyN p sr))) &&
              entries.all (fun (sk, sr) =>
                entries.any (fun (sk', sr') =>
                  decide (sk' = sk.rename p.inverse) &&
                  decide (sr' = SlotRef.perm slotKeyP slotKeyD slotKeyN p.inverse sr))))
      else false) = true

namespace Model
variable {d : Nat} {sizes : Fin d → Nat}
variable {VarCount PCount PhaseCount DCount NCount ActCount TauCount FamCount : Nat}
variable {consts : List (ConstVal sizes)} {gens : List (FinPerm sizes)}
variable {A : Type} [HasNatAtom A]
variable (m : Model d sizes VarCount PCount PhaseCount DCount NCount ActCount TauCount FamCount consts gens A)

abbrev SlotState (_m : Model d sizes VarCount PCount PhaseCount DCount NCount ActCount TauCount FamCount consts gens A) :=
  ConfluenceRule.State (Val sizes A) PCount PhaseCount DCount NCount
abbrev ExtVar (_m : Model d sizes VarCount PCount PhaseCount DCount NCount ActCount TauCount FamCount consts gens A) :=
  Fin VarCount ⊕ Fin consts.length

def actInfo : Fin ActCount → Option (Nat × List (Key sizes)) :=
  fun a => some ((m.actFam a).val, m.actArgs a)

def permP (p : GroupPerm sizes) : Fin PCount → Fin PCount := permIdx m.slotKeyP p
def permD (p : GroupPerm sizes) : Fin DCount → Fin DCount := permIdx m.slotKeyD p
def permN (p : GroupPerm sizes) : Fin NCount → Fin NCount := permIdx m.slotKeyN p
def permA (p : GroupPerm sizes) : Fin ActCount → Fin ActCount := permIdx m.actInfo p

def renameSlotState (p : GroupPerm sizes) (s : m.SlotState) : m.SlotState :=
  (fun i => s.1 (m.permP p.inverse i),
   fun j => renameVal p (s.2.1 (m.permD p.inverse j)),
   fun k => s.2.2 (m.permN p.inverse k))

def decodeSlot (s : m.SlotState) : SlotRef PCount DCount NCount → Val sizes A
  | .phase i => Val.atom (m.ops.atomVal (m.phaseAtom i (s.1 i)))
  | .data j => s.2.1 j
  | .nat k => Val.atom (HasNatAtom.natAtom (s.2.2 k))

def decodeState (s : m.SlotState) : EquivRule.State (Fin VarCount) sizes A :=
  fun v =>
    match m.varLayout v with
    | .scalar r => m.decodeSlot s r
    | .map entries => Val.fn (entries.map (fun (sk, sr) => (sk.eval m.ops, m.decodeSlot s sr)))

def liftSlot (s : m.SlotState) : EquivRule.State m.ExtVar sizes A :=
  SubgroupSymRule.liftState consts m.ops (m.decodeState s)

def applyWrites (a : Fin ActCount)
    (p : Fin PCount → Fin PhaseCount) (dv : Fin DCount → Val sizes A) (n : Fin NCount → Nat)
    (w : m.SlotState) : m.SlotState :=
  (fun i => if m.writesPhase a i then w.1 i else p i,
   fun j => if m.writesData a j then w.2.1 j else dv j,
   fun k => if m.writesNat a k then w.2.2 k else n k)

def obsSlotState (pObs : Fin PCount → Nat) (dObs : Fin DCount → Val sizes A) (nObs : Fin NCount → Nat) :
    m.SlotState :=
  (fun i => obsClassRep m.defaultPhase m.obsPhaseClass i (pObs i), dObs, nObs)

/-- Connected `ConfluenceRule.SlotModel` instantiated directly from `m`'s
`EquivRule` ASTs on `SlotState`. -/
def slotModel : SlotModel (Val sizes A) m.SlotState PCount PhaseCount DCount NCount ActCount TauCount where
  toSlotSpec := m.toSlotSpec
  defaultVal := Val.err
  initial := fun s => evalForm m.ops (m.liftSlot s) (m.liftSlot s) (argsEnv []) m.initForm
  tauGuard := fun t p dv n =>
    let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩
    let ls := m.liftSlot (p, dv, n)
    evalForm m.ops ls ls (argsEnv (m.actArgs ta)) (m.tauGuardForm (m.actFam ta))
  tauCond := fun t cid p dv n =>
    let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩
    let ls := m.liftSlot (p, dv, n)
    evalForm m.ops ls ls (argsEnv (m.actArgs ta)) (m.tauCondForm (m.actFam ta) cid)
  tauData := fun t p dv n j =>
    let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩
    let ls := m.liftSlot (p, dv, n)
    evalExpr m.ops ls ls (argsEnv (m.actArgs ta)) (m.tauDataExpr (m.actFam ta) (m.slotBlockD j))
  tauNatOther := fun t p dv n k =>
    let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩
    let ls := m.liftSlot (p, dv, n)
    valToNat (evalExpr m.ops ls ls (argsEnv (m.actArgs ta)) (m.tauNatOtherExpr (m.actFam ta) (m.slotBlockN k)))
  actGuard := fun a w p dv n =>
    let cur := m.liftSlot (p, dv, n)
    let nxt := m.liftSlot (m.applyWrites a p dv n w)
    evalForm m.ops cur nxt (argsEnv (m.actArgs a)) (m.actForm (m.actFam a))
  actPhase := fun _ w _ _ _ i => w.1 i
  actData := fun _ w _ _ _ j => w.2.1 j
  actNat := fun _ w _ _ _ k => w.2.2 k
  observe := fun pObs dObs nObs =>
    let ls := m.liftSlot (m.obsSlotState pObs dObs nObs)
    evalForm m.ops ls ls (argsEnv []) m.obsForm

/-- Structural equivariance bundle proved by induction over `GeneratedMem gens`. -/
structure Preserves (p : GroupPerm sizes) : Prop where
  fixesC : fixesConsts consts p = true
  closedP : InfoClosed m.slotKeyP p
  closedD : InfoClosed m.slotKeyD p
  closedN : InfoClosed m.slotKeyN p
  closedA : InfoClosed m.actInfo p
  phaseRankEq : ∀ i ph, m.phaseRank (m.permP p i) ph = m.phaseRank i ph
  obsPhaseEq : ∀ i ph, m.obsPhaseClass (m.permP p i) ph = m.obsPhaseClass i ph
  phaseAtomEq : ∀ i ph, m.phaseAtom (m.permP p i) ph = m.phaseAtom i ph
  obsDataEq : ∀ j, m.obsData (m.permD p j) = m.obsData j
  blockDEq : ∀ j, m.slotBlockD (m.permD p j) = m.slotBlockD j
  natKindEq : ∀ k, m.natMeasureKind (m.permN p k) = m.natMeasureKind k
  obsNatEq : ∀ k, m.obsNat (m.permN p k) = m.obsNat k
  blockNEq : ∀ k, m.slotBlockN (m.permN p k) = m.slotBlockN k
  actFamEq : ∀ a, m.actFam (m.permA p a) = m.actFam a
  tauIff : ∀ a, (m.permA p a).val < TauCount ↔ a.val < TauCount
  readsPEq : ∀ a i, m.readsPhase (m.permA p a) (m.permP p i) = m.readsPhase a i
  writesPEq : ∀ a i, m.writesPhase (m.permA p a) (m.permP p i) = m.writesPhase a i
  guardPEq : ∀ a i, m.guardPhase (m.permA p a) (m.permP p i) = m.guardPhase a i
  readsDEq : ∀ a j, m.readsData (m.permA p a) (m.permD p j) = m.readsData a j
  writesDEq : ∀ a j, m.writesData (m.permA p a) (m.permD p j) = m.writesData a j
  readsNEq : ∀ a k, m.readsNat (m.permA p a) (m.permN p k) = m.readsNat a k
  writesNEq : ∀ a k, m.writesNat (m.permA p a) (m.permN p k) = m.writesNat a k
  tauPhaseEq : ∀ (t : Fin TauCount) (ht' : (m.permA p ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val < TauCount) (i : Fin PCount),
    m.tauPhaseExpr ⟨(m.permA p ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val, ht'⟩ (m.permP p i) = m.tauPhaseExpr t i
  tauNatEq : ∀ (t : Fin TauCount) (ht' : (m.permA p ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val < TauCount) (k : Fin NCount),
    m.tauNatOp ⟨(m.permA p ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val, ht'⟩ (m.permN p k) = m.tauNatOp t k
  varLayoutOk : ∀ v, match m.varLayout v with
    | .scalar r => SlotRef.perm m.slotKeyP m.slotKeyD m.slotKeyN p r = r
    | .map entries =>
        (∀ e ∈ entries, (e.1.rename p, SlotRef.perm m.slotKeyP m.slotKeyD m.slotKeyN p e.2) ∈ entries) ∧
        (∀ e ∈ entries, (e.1.rename p.inverse, SlotRef.perm m.slotKeyP m.slotKeyD m.slotKeyN p.inverse e.2) ∈ entries)

private theorem slotRef_perm_identity (r : SlotRef PCount DCount NCount) :
    SlotRef.perm m.slotKeyP m.slotKeyD m.slotKeyN GroupPerm.identity r = r := by
  cases r with
  | phase i => exact congrArg SlotRef.phase (permIdx_identity m.slotPUnique i)
  | data j => exact congrArg SlotRef.data (permIdx_identity m.slotDUnique j)
  | nat k => exact congrArg SlotRef.nat (permIdx_identity m.slotNUnique k)

private theorem slotRef_perm_then {p q : GroupPerm sizes}
    (hpP : InfoClosed m.slotKeyP p) (hqP : InfoClosed m.slotKeyP q)
    (hpD : InfoClosed m.slotKeyD p) (hqD : InfoClosed m.slotKeyD q)
    (hpN : InfoClosed m.slotKeyN p) (hqN : InfoClosed m.slotKeyN q)
    (r : SlotRef PCount DCount NCount) :
    SlotRef.perm m.slotKeyP m.slotKeyD m.slotKeyN (p.then q) r =
    SlotRef.perm m.slotKeyP m.slotKeyD m.slotKeyN q (SlotRef.perm m.slotKeyP m.slotKeyD m.slotKeyN p r) := by
  cases r with
  | phase i => exact congrArg SlotRef.phase (permIdx_then m.slotPUnique hpP hqP i)
  | data j => exact congrArg SlotRef.data (permIdx_then m.slotDUnique hpD hqD j)
  | nat k => exact congrArg SlotRef.nat (permIdx_then m.slotNUnique hpN hqN k)

private theorem slotRef_perm_left {p : GroupPerm sizes}
    (hpP : InfoClosed m.slotKeyP p) (hpD : InfoClosed m.slotKeyD p) (hpN : InfoClosed m.slotKeyN p)
    (r : SlotRef PCount DCount NCount) :
    SlotRef.perm m.slotKeyP m.slotKeyD m.slotKeyN p.inverse (SlotRef.perm m.slotKeyP m.slotKeyD m.slotKeyN p r) = r := by
  cases r with
  | phase i => exact congrArg SlotRef.phase (permIdx_left m.slotPUnique hpP i)
  | data j => exact congrArg SlotRef.data (permIdx_left m.slotDUnique hpD j)
  | nat k => exact congrArg SlotRef.nat (permIdx_left m.slotNUnique hpN k)

private theorem slotKey_rename_identity (_m : Model d sizes VarCount PCount PhaseCount DCount NCount ActCount TauCount FamCount consts gens A)
    (sk : SlotKey sizes) :
    sk.rename GroupPerm.identity = sk := by
  cases sk with
  | fixed _ => rfl
  | sym k => cases k; rfl

private theorem slotKey_rename_then (_m : Model d sizes VarCount PCount PhaseCount DCount NCount ActCount TauCount FamCount consts gens A)
    (p q : GroupPerm sizes) (sk : SlotKey sizes) :
    sk.rename (p.then q) = (sk.rename p).rename q := by
  cases sk with
  | fixed _ => rfl
  | sym k => cases k; rfl

private theorem permP_id (i : Fin PCount) : m.permP GroupPerm.identity i = i := permIdx_identity m.slotPUnique i
private theorem permD_id (j : Fin DCount) : m.permD GroupPerm.identity j = j := permIdx_identity m.slotDUnique j
private theorem permN_id (k : Fin NCount) : m.permN GroupPerm.identity k = k := permIdx_identity m.slotNUnique k
private theorem permA_id (a : Fin ActCount) : m.permA GroupPerm.identity a = a := permIdx_identity m.actUnique a

private theorem permP_then {p q : GroupPerm sizes} (hp : InfoClosed m.slotKeyP p) (hq : InfoClosed m.slotKeyP q) (i : Fin PCount) :
    m.permP (p.then q) i = m.permP q (m.permP p i) := permIdx_then m.slotPUnique hp hq i
private theorem permD_then {p q : GroupPerm sizes} (hp : InfoClosed m.slotKeyD p) (hq : InfoClosed m.slotKeyD q) (j : Fin DCount) :
    m.permD (p.then q) j = m.permD q (m.permD p j) := permIdx_then m.slotDUnique hp hq j
private theorem permN_then {p q : GroupPerm sizes} (hp : InfoClosed m.slotKeyN p) (hq : InfoClosed m.slotKeyN q) (k : Fin NCount) :
    m.permN (p.then q) k = m.permN q (m.permN p k) := permIdx_then m.slotNUnique hp hq k
private theorem permA_then {p q : GroupPerm sizes} (hp : InfoClosed m.actInfo p) (hq : InfoClosed m.actInfo q) (a : Fin ActCount) :
    m.permA (p.then q) a = m.permA q (m.permA p a) := permIdx_then m.actUnique hp hq a

private theorem permP_right {p : GroupPerm sizes} (hp : InfoClosed m.slotKeyP p) (i : Fin PCount) :
    m.permP p (m.permP p.inverse i) = i := permIdx_right m.slotPUnique hp i
private theorem permD_right {p : GroupPerm sizes} (hp : InfoClosed m.slotKeyD p) (j : Fin DCount) :
    m.permD p (m.permD p.inverse j) = j := permIdx_right m.slotDUnique hp j
private theorem permN_right {p : GroupPerm sizes} (hp : InfoClosed m.slotKeyN p) (k : Fin NCount) :
    m.permN p (m.permN p.inverse k) = k := permIdx_right m.slotNUnique hp k
private theorem permA_right {p : GroupPerm sizes} (hp : InfoClosed m.actInfo p) (a : Fin ActCount) :
    m.permA p (m.permA p.inverse a) = a := permIdx_right m.actUnique hp a

private theorem preserves_identity : m.Preserves GroupPerm.identity where
  fixesC := fixesConsts_identity consts
  closedP := InfoClosed.identity m.slotKeyP
  closedD := InfoClosed.identity m.slotKeyD
  closedN := InfoClosed.identity m.slotKeyN
  closedA := InfoClosed.identity m.actInfo
  phaseRankEq i ph := by rw [m.permP_id]
  obsPhaseEq i ph := by rw [m.permP_id]
  phaseAtomEq i ph := by rw [m.permP_id]
  obsDataEq j := by rw [m.permD_id]
  blockDEq j := by rw [m.permD_id]
  natKindEq k := by rw [m.permN_id]
  obsNatEq k := by rw [m.permN_id]
  blockNEq k := by rw [m.permN_id]
  actFamEq a := by rw [m.permA_id]
  tauIff a := by rw [m.permA_id]
  readsPEq a i := by rw [m.permA_id, m.permP_id]
  writesPEq a i := by rw [m.permA_id, m.permP_id]
  guardPEq a i := by rw [m.permA_id, m.permP_id]
  readsDEq a j := by rw [m.permA_id, m.permD_id]
  writesDEq a j := by rw [m.permA_id, m.permD_id]
  readsNEq a k := by rw [m.permA_id, m.permN_id]
  writesNEq a k := by rw [m.permA_id, m.permN_id]
  tauPhaseEq t ht' i := by
    have hv : (m.permA GroupPerm.identity ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val = t.val :=
      congrArg Fin.val (m.permA_id ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩)
    have htEq : (⟨(m.permA GroupPerm.identity ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val, ht'⟩ : Fin TauCount) = t :=
      Fin.ext hv
    rw [htEq, m.permP_id]
  tauNatEq t ht' k := by
    have hv : (m.permA GroupPerm.identity ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val = t.val :=
      congrArg Fin.val (m.permA_id ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩)
    have htEq : (⟨(m.permA GroupPerm.identity ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val, ht'⟩ : Fin TauCount) = t :=
      Fin.ext hv
    rw [htEq, m.permN_id]
  varLayoutOk v := by
    cases hv : m.varLayout v with
    | scalar r => exact m.slotRef_perm_identity r
    | map entries =>
      constructor
      · intro e he
        rw [m.slotKey_rename_identity, m.slotRef_perm_identity]
        exact he
      · intro e he
        have hid : GroupPerm.identity (sizes := sizes).inverse = GroupPerm.identity := rfl
        rw [hid, m.slotKey_rename_identity, m.slotRef_perm_identity]
        exact he

private theorem preserves_then {p q : GroupPerm sizes}
    (hp : m.Preserves p) (hq : m.Preserves q) : m.Preserves (p.then q) where
  fixesC := fixesConsts_then consts p q hp.fixesC hq.fixesC
  closedP := InfoClosed.then hp.closedP hq.closedP
  closedD := InfoClosed.then hp.closedD hq.closedD
  closedN := InfoClosed.then hp.closedN hq.closedN
  closedA := InfoClosed.then hp.closedA hq.closedA
  phaseRankEq i ph := by rw [m.permP_then hp.closedP hq.closedP]; exact (hq.phaseRankEq _ ph).trans (hp.phaseRankEq i ph)
  obsPhaseEq i ph := by rw [m.permP_then hp.closedP hq.closedP]; exact (hq.obsPhaseEq _ ph).trans (hp.obsPhaseEq i ph)
  phaseAtomEq i ph := by rw [m.permP_then hp.closedP hq.closedP]; exact (hq.phaseAtomEq _ ph).trans (hp.phaseAtomEq i ph)
  obsDataEq j := by rw [m.permD_then hp.closedD hq.closedD]; exact (hq.obsDataEq _).trans (hp.obsDataEq j)
  blockDEq j := by rw [m.permD_then hp.closedD hq.closedD]; exact (hq.blockDEq _).trans (hp.blockDEq j)
  natKindEq k := by rw [m.permN_then hp.closedN hq.closedN]; exact (hq.natKindEq _).trans (hp.natKindEq k)
  obsNatEq k := by rw [m.permN_then hp.closedN hq.closedN]; exact (hq.obsNatEq _).trans (hp.obsNatEq k)
  blockNEq k := by rw [m.permN_then hp.closedN hq.closedN]; exact (hq.blockNEq _).trans (hp.blockNEq k)
  actFamEq a := by rw [m.permA_then hp.closedA hq.closedA]; exact (hq.actFamEq _).trans (hp.actFamEq a)
  tauIff a := by rw [m.permA_then hp.closedA hq.closedA]; exact (hq.tauIff _).trans (hp.tauIff a)
  readsPEq a i := by rw [m.permA_then hp.closedA hq.closedA, m.permP_then hp.closedP hq.closedP]; exact (hq.readsPEq _ _).trans (hp.readsPEq a i)
  writesPEq a i := by rw [m.permA_then hp.closedA hq.closedA, m.permP_then hp.closedP hq.closedP]; exact (hq.writesPEq _ _).trans (hp.writesPEq a i)
  guardPEq a i := by rw [m.permA_then hp.closedA hq.closedA, m.permP_then hp.closedP hq.closedP]; exact (hq.guardPEq _ _).trans (hp.guardPEq a i)
  readsDEq a j := by rw [m.permA_then hp.closedA hq.closedA, m.permD_then hp.closedD hq.closedD]; exact (hq.readsDEq _ _).trans (hp.readsDEq a j)
  writesDEq a j := by rw [m.permA_then hp.closedA hq.closedA, m.permD_then hp.closedD hq.closedD]; exact (hq.writesDEq _ _).trans (hp.writesDEq a j)
  readsNEq a k := by rw [m.permA_then hp.closedA hq.closedA, m.permN_then hp.closedN hq.closedN]; exact (hq.readsNEq _ _).trans (hp.readsNEq a k)
  writesNEq a k := by rw [m.permA_then hp.closedA hq.closedA, m.permN_then hp.closedN hq.closedN]; exact (hq.writesNEq _ _).trans (hp.writesNEq a k)
  tauPhaseEq t ht' i := by
    have hmid : (m.permA p ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val < TauCount := (hp.tauIff _).mpr t.isLt
    let t1 : Fin TauCount := ⟨(m.permA p ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val, hmid⟩
    have hv : (m.permA (p.then q) ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val =
        (m.permA q ⟨t1.val, Nat.lt_of_lt_of_le t1.isLt m.tauLe⟩).val :=
      congrArg Fin.val (m.permA_then hp.closedA hq.closedA _)
    have ht2 : (m.permA q ⟨t1.val, Nat.lt_of_lt_of_le t1.isLt m.tauLe⟩).val < TauCount := (hq.tauIff _).mpr t1.isLt
    have hfin : (⟨(m.permA (p.then q) ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val, ht'⟩ : Fin TauCount) =
        ⟨(m.permA q ⟨t1.val, Nat.lt_of_lt_of_le t1.isLt m.tauLe⟩).val, ht2⟩ := Fin.ext hv
    rw [hfin, m.permP_then hp.closedP hq.closedP]
    exact (hq.tauPhaseEq t1 ht2 (m.permP p i)).trans (hp.tauPhaseEq t hmid i)
  tauNatEq t ht' k := by
    have hmid : (m.permA p ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val < TauCount := (hp.tauIff _).mpr t.isLt
    let t1 : Fin TauCount := ⟨(m.permA p ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val, hmid⟩
    have hv : (m.permA (p.then q) ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val =
        (m.permA q ⟨t1.val, Nat.lt_of_lt_of_le t1.isLt m.tauLe⟩).val :=
      congrArg Fin.val (m.permA_then hp.closedA hq.closedA _)
    have ht2 : (m.permA q ⟨t1.val, Nat.lt_of_lt_of_le t1.isLt m.tauLe⟩).val < TauCount := (hq.tauIff _).mpr t1.isLt
    have hfin : (⟨(m.permA (p.then q) ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val, ht'⟩ : Fin TauCount) =
        ⟨(m.permA q ⟨t1.val, Nat.lt_of_lt_of_le t1.isLt m.tauLe⟩).val, ht2⟩ := Fin.ext hv
    rw [hfin, m.permN_then hp.closedN hq.closedN]
    exact (hq.tauNatEq t1 ht2 (m.permN p k)).trans (hp.tauNatEq t hmid k)
  varLayoutOk v := by
    have hpv := hp.varLayoutOk v
    have hqv := hq.varLayoutOk v
    cases hv : m.varLayout v with
    | scalar r =>
      simp only [hv] at hpv hqv ⊢
      rw [m.slotRef_perm_then hp.closedP hq.closedP hp.closedD hq.closedD hp.closedN hq.closedN, hpv, hqv]
    | map entries =>
      simp only [hv] at hpv hqv ⊢
      constructor
      · intro e he
        rw [m.slotKey_rename_then, m.slotRef_perm_then hp.closedP hq.closedP hp.closedD hq.closedD hp.closedN hq.closedN]
        exact hqv.1 _ (hpv.1 e he)
      · intro e he
        have hinv : (p.then q).inverse = q.inverse.then p.inverse := GroupPerm.ext (fun _ _ => rfl)
        rw [hinv, m.slotKey_rename_then,
          m.slotRef_perm_then (InfoClosed.inverse hq.closedP) (InfoClosed.inverse hp.closedP)
            (InfoClosed.inverse hq.closedD) (InfoClosed.inverse hp.closedD)
            (InfoClosed.inverse hq.closedN) (InfoClosed.inverse hp.closedN)]
        exact hpv.2 _ (hqv.2 e he)

private theorem preserves_inverse {p : GroupPerm sizes}
    (hp : m.Preserves p) : m.Preserves p.inverse where
  fixesC := fixesConsts_inverse consts p hp.fixesC
  closedP := InfoClosed.inverse hp.closedP
  closedD := InfoClosed.inverse hp.closedD
  closedN := InfoClosed.inverse hp.closedN
  closedA := InfoClosed.inverse hp.closedA
  phaseRankEq i ph := by have h := hp.phaseRankEq (m.permP p.inverse i) ph; rw [m.permP_right hp.closedP] at h; exact h.symm
  obsPhaseEq i ph := by have h := hp.obsPhaseEq (m.permP p.inverse i) ph; rw [m.permP_right hp.closedP] at h; exact h.symm
  phaseAtomEq i ph := by have h := hp.phaseAtomEq (m.permP p.inverse i) ph; rw [m.permP_right hp.closedP] at h; exact h.symm
  obsDataEq j := by have h := hp.obsDataEq (m.permD p.inverse j); rw [m.permD_right hp.closedD] at h; exact h.symm
  blockDEq j := by have h := hp.blockDEq (m.permD p.inverse j); rw [m.permD_right hp.closedD] at h; exact h.symm
  natKindEq k := by have h := hp.natKindEq (m.permN p.inverse k); rw [m.permN_right hp.closedN] at h; exact h.symm
  obsNatEq k := by have h := hp.obsNatEq (m.permN p.inverse k); rw [m.permN_right hp.closedN] at h; exact h.symm
  blockNEq k := by have h := hp.blockNEq (m.permN p.inverse k); rw [m.permN_right hp.closedN] at h; exact h.symm
  actFamEq a := by have h := hp.actFamEq (m.permA p.inverse a); rw [m.permA_right hp.closedA] at h; exact h.symm
  tauIff a := by have h := hp.tauIff (m.permA p.inverse a); rw [m.permA_right hp.closedA] at h; exact h.symm
  readsPEq a i := by have h := hp.readsPEq (m.permA p.inverse a) (m.permP p.inverse i); rw [m.permA_right hp.closedA, m.permP_right hp.closedP] at h; exact h.symm
  writesPEq a i := by have h := hp.writesPEq (m.permA p.inverse a) (m.permP p.inverse i); rw [m.permA_right hp.closedA, m.permP_right hp.closedP] at h; exact h.symm
  guardPEq a i := by have h := hp.guardPEq (m.permA p.inverse a) (m.permP p.inverse i); rw [m.permA_right hp.closedA, m.permP_right hp.closedP] at h; exact h.symm
  readsDEq a j := by have h := hp.readsDEq (m.permA p.inverse a) (m.permD p.inverse j); rw [m.permA_right hp.closedA, m.permD_right hp.closedD] at h; exact h.symm
  writesDEq a j := by have h := hp.writesDEq (m.permA p.inverse a) (m.permD p.inverse j); rw [m.permA_right hp.closedA, m.permD_right hp.closedD] at h; exact h.symm
  readsNEq a k := by have h := hp.readsNEq (m.permA p.inverse a) (m.permN p.inverse k); rw [m.permA_right hp.closedA, m.permN_right hp.closedN] at h; exact h.symm
  writesNEq a k := by have h := hp.writesNEq (m.permA p.inverse a) (m.permN p.inverse k); rw [m.permA_right hp.closedA, m.permN_right hp.closedN] at h; exact h.symm
  tauPhaseEq t ht' i := by
    let t' : Fin TauCount := ⟨(m.permA p.inverse ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val, ht'⟩
    have ha : m.permA p ⟨t'.val, Nat.lt_of_lt_of_le t'.isLt m.tauLe⟩ =
        ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ := m.permA_right hp.closedA _
    have hv : (m.permA p ⟨t'.val, Nat.lt_of_lt_of_le t'.isLt m.tauLe⟩).val = t.val := congrArg Fin.val ha
    have htback : (m.permA p ⟨t'.val, Nat.lt_of_lt_of_le t'.isLt m.tauLe⟩).val < TauCount := by rw [hv]; exact t.isLt
    have h := hp.tauPhaseEq t' htback (m.permP p.inverse i)
    have hfin : (⟨(m.permA p ⟨t'.val, Nat.lt_of_lt_of_le t'.isLt m.tauLe⟩).val, htback⟩ : Fin TauCount) = t := Fin.ext hv
    rw [hfin, m.permP_right hp.closedP] at h
    exact h.symm
  tauNatEq t ht' k := by
    let t' : Fin TauCount := ⟨(m.permA p.inverse ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val, ht'⟩
    have ha : m.permA p ⟨t'.val, Nat.lt_of_lt_of_le t'.isLt m.tauLe⟩ =
        ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩ := m.permA_right hp.closedA _
    have hv : (m.permA p ⟨t'.val, Nat.lt_of_lt_of_le t'.isLt m.tauLe⟩).val = t.val := congrArg Fin.val ha
    have htback : (m.permA p ⟨t'.val, Nat.lt_of_lt_of_le t'.isLt m.tauLe⟩).val < TauCount := by rw [hv]; exact t.isLt
    have h := hp.tauNatEq t' htback (m.permN p.inverse k)
    have hfin : (⟨(m.permA p ⟨t'.val, Nat.lt_of_lt_of_le t'.isLt m.tauLe⟩).val, htback⟩ : Fin TauCount) = t := Fin.ext hv
    rw [hfin, m.permN_right hp.closedN] at h
    exact h.symm
  varLayoutOk v := by
    have hpv := hp.varLayoutOk v
    cases hv : m.varLayout v with
    | scalar r =>
      simp only [hv] at hpv ⊢
      have h := congrArg (SlotRef.perm m.slotKeyP m.slotKeyD m.slotKeyN p.inverse) hpv
      rw [m.slotRef_perm_left hp.closedP hp.closedD hp.closedN] at h
      exact h.symm
    | map entries =>
      simp only [hv] at hpv ⊢
      have hinv : p.inverse.inverse = p := GroupPerm.ext (fun _ _ => rfl)
      rw [hinv]
      exact ⟨hpv.2, hpv.1⟩

private theorem preserves_gen (fp : FinPerm sizes) (hmem : fp ∈ gens) (hvalid : fp.isValid = true) :
    m.Preserves (fp.toGroupPerm hvalid) := by
  have hall := (List.all_eq_true.mp m.genSymOk) fp hmem
  simp only [hvalid, ↓reduceDIte, Bool.and_eq_true] at hall
  rcases hall with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hClP, hClD⟩, hClN⟩, hClA⟩, hP⟩, hD⟩, hN⟩, hAct⟩, hTau⟩, hVar⟩
  have hFix : fixesConsts consts (fp.toGroupPerm hvalid) = true := by
    have hg := (List.all_eq_true.mp m.generatorsValidOk) fp hmem
    have hf := (Bool.and_eq_true _ _ |>.mp hg).2
    rwa [FinPerm.fixesConsts_eq consts fp hvalid] at hf
  refine {
    fixesC := hFix
    closedP := infoClosedByPerm_sound hClP
    closedD := infoClosedByPerm_sound hClD
    closedN := infoClosedByPerm_sound hClN
    closedA := infoClosedByPerm_sound hClA
    phaseRankEq := fun i ph => by
      have h := finAll_eq_true (finAll_eq_true hP i) ph
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1
    obsPhaseEq := fun i ph => by
      have h := finAll_eq_true (finAll_eq_true hP i) ph
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.2
    phaseAtomEq := fun i ph => by
      have h := finAll_eq_true (finAll_eq_true hP i) ph
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2
    obsDataEq := fun j => by
      have h := finAll_eq_true hD j
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    blockDEq := fun j => by
      have h := finAll_eq_true hD j
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2
    natKindEq := fun k => by
      have h := finAll_eq_true hN k
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1
    obsNatEq := fun k => by
      have h := finAll_eq_true hN k
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.2
    blockNEq := fun k => by
      have h := finAll_eq_true hN k
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2
    actFamEq := fun a => by
      have h := finAll_eq_true hAct a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.1
    tauIff := fun a => by
      have h := finAll_eq_true hAct a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.2
    readsPEq := fun a i => by
      have h := finAll_eq_true hAct a
      simp only [Bool.and_eq_true] at h
      have hi := finAll_eq_true h.1.1.2 i
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact hi.1.1
    writesPEq := fun a i => by
      have h := finAll_eq_true hAct a
      simp only [Bool.and_eq_true] at h
      have hi := finAll_eq_true h.1.1.2 i
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact hi.1.2
    guardPEq := fun a i => by
      have h := finAll_eq_true hAct a
      simp only [Bool.and_eq_true] at h
      have hi := finAll_eq_true h.1.1.2 i
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact hi.2
    readsDEq := fun a j => by
      have h := finAll_eq_true hAct a
      simp only [Bool.and_eq_true] at h
      have hj := finAll_eq_true h.1.2 j
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      exact hj.1
    writesDEq := fun a j => by
      have h := finAll_eq_true hAct a
      simp only [Bool.and_eq_true] at h
      have hj := finAll_eq_true h.1.2 j
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      exact hj.2
    readsNEq := fun a k => by
      have h := finAll_eq_true hAct a
      simp only [Bool.and_eq_true] at h
      have hk := finAll_eq_true h.2 k
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      exact hk.1
    writesNEq := fun a k => by
      have h := finAll_eq_true hAct a
      simp only [Bool.and_eq_true] at h
      have hk := finAll_eq_true h.2 k
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      exact hk.2
    tauPhaseEq := fun t ht' i => by
      have ht := finAll_eq_true hTau t
      have ht'2 : (permIdx (fun a => some ((m.actFam a).val, m.actArgs a)) (fp.toGroupPerm hvalid) ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val < TauCount := ht'
      simp only [ht'2, ↓reduceDIte, Bool.and_eq_true] at ht
      exact of_decide_eq_true (finAll_eq_true ht.1 i)
    tauNatEq := fun t ht' k => by
      have ht := finAll_eq_true hTau t
      have ht'2 : (permIdx (fun a => some ((m.actFam a).val, m.actArgs a)) (fp.toGroupPerm hvalid) ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val < TauCount := ht'
      simp only [ht'2, ↓reduceDIte, Bool.and_eq_true] at ht
      exact of_decide_eq_true (finAll_eq_true ht.2 k)
    varLayoutOk := fun v => by
      have hv := finAll_eq_true hVar v
      cases hlv : m.varLayout v with
      | scalar r =>
        simp only [hlv, decide_eq_true_eq] at hv
        exact hv
      | map entries =>
        simp only [hlv, Bool.and_eq_true, List.all_eq_true] at hv
        constructor
        · intro e he
          obtain ⟨e', he', heq⟩ := List.any_eq_true.mp (hv.1 e he)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
          have : (e.1.rename (fp.toGroupPerm hvalid), SlotRef.perm m.slotKeyP m.slotKeyD m.slotKeyN (fp.toGroupPerm hvalid) e.2) = e' :=
            Prod.ext heq.1.symm heq.2.symm
          rw [this]; exact he'
        · intro e he
          obtain ⟨e', he', heq⟩ := List.any_eq_true.mp (hv.2 e he)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
          have : (e.1.rename (fp.toGroupPerm hvalid).inverse, SlotRef.perm m.slotKeyP m.slotKeyD m.slotKeyN (fp.toGroupPerm hvalid).inverse e.2) = e' :=
            Prod.ext heq.1.symm heq.2.symm
          rw [this]; exact he'
  }

theorem preserves_generated {p : GroupPerm sizes} (hp : GeneratedMem gens p) : m.Preserves p := by
  induction hp with
  | identity => exact m.preserves_identity
  | gen fp hmem hvalid => exact m.preserves_gen fp hmem hvalid
  | comp _ _ ihp ihq => exact m.preserves_then ihp ihq
  | inverse _ ih => exact m.preserves_inverse ih

theorem actArgs_permA {p : GroupPerm sizes} (hp : m.Preserves p) (a : Fin ActCount) :
    m.actArgs (m.permA p a) = keyListRename p (m.actArgs a) := by
  have h := permIdx_info_some hp.closedA (i := a) (blk := (m.actFam a).val) (ks := m.actArgs a) rfl
  simp only [actInfo, Option.some.injEq, Prod.mk.injEq] at h
  exact h.2

theorem renameSlotState_identity (s : m.SlotState) :
    m.renameSlotState GroupPerm.identity s = s := by
  have hid : GroupPerm.identity (sizes := sizes).inverse = GroupPerm.identity := rfl
  apply Prod.ext
  · funext i
    simp only [renameSlotState, hid, m.permP_id]
  · apply Prod.ext
    · funext j
      simp only [renameSlotState, hid, m.permD_id, renameVal_identity]
    · funext k
      simp only [renameSlotState, hid, m.permN_id]

theorem renameSlotState_then (p q : GroupPerm sizes) (s : m.SlotState) :
    m.renameSlotState (p.then q) s = m.renameSlotState q (m.renameSlotState p s) := by
  have hinv : (p.then q).inverse = q.inverse.then p.inverse := GroupPerm.ext (fun _ _ => rfl)
  apply Prod.ext
  · funext i
    simp only [renameSlotState, permP, hinv,
      permIdx_then m.slotPUnique (infoAllSortKeys_closed m.slotPFull q.inverse) (infoAllSortKeys_closed m.slotPFull p.inverse)]
  · apply Prod.ext
    · funext j
      simp only [renameSlotState, permD, hinv,
        permIdx_then m.slotDUnique (infoAllSortKeys_closed m.slotDFull q.inverse) (infoAllSortKeys_closed m.slotDFull p.inverse),
        renameVal_then]
    · funext k
      simp only [renameSlotState, permN, hinv,
        permIdx_then m.slotNUnique (infoAllSortKeys_closed m.slotNFull q.inverse) (infoAllSortKeys_closed m.slotNFull p.inverse)]

theorem renameSlotState_inverse (p : GroupPerm sizes) (s : m.SlotState) :
    m.renameSlotState p.inverse (m.renameSlotState p s) = s := by
  rw [← m.renameSlotState_then p p.inverse s, GroupPerm.then_inverse, m.renameSlotState_identity]

theorem decodeSlot_rename {p : GroupPerm sizes} (hp : m.Preserves p) (s : m.SlotState)
    (r : SlotRef PCount DCount NCount) :
    m.decodeSlot (m.renameSlotState p s) (SlotRef.perm m.slotKeyP m.slotKeyD m.slotKeyN p r) =
    renameVal p (m.decodeSlot s r) := by
  cases r with
  | phase i =>
    simp only [SlotRef.perm, decodeSlot, renameSlotState]
    rw [permP, permIdx_left m.slotPUnique hp.closedP]
    have ha := hp.phaseAtomEq i (s.1 i)
    simp only [permP] at ha
    rw [ha]
    rfl
  | data j =>
    simp only [SlotRef.perm, decodeSlot, renameSlotState]
    rw [permD, permIdx_left m.slotDUnique hp.closedD]
  | nat k =>
    simp only [SlotRef.perm, decodeSlot, renameSlotState]
    rw [permN, permIdx_left m.slotNUnique hp.closedN]
    rfl

theorem decodeState_rename {p : GroupPerm sizes} (hp : m.Preserves p) (s : m.SlotState) :
    m.decodeState (m.renameSlotState p s) = EquivRule.renameState p (m.decodeState s) := by
  funext v
  have hv := hp.varLayoutOk v
  simp only [decodeState, EquivRule.renameState]
  cases hlv : m.varLayout v with
  | scalar r =>
    simp only [hlv] at hv ⊢
    have h := m.decodeSlot_rename hp s r
    rw [hv] at h
    exact h
  | map entries =>
    simp only [hlv] at hv ⊢
    rw [Val.rename_fn, List.map_map, Val.fn_eq_iff]
    intro kv
    simp only [List.mem_map, Function.comp_def]
    constructor
    · rintro ⟨⟨sk, sr⟩, hmem, rfl⟩
      have hback := hv.2 (sk, sr) hmem
      refine ⟨(sk.rename p.inverse, SlotRef.perm m.slotKeyP m.slotKeyD m.slotKeyN p.inverse sr), hback, ?_⟩
      apply Prod.ext
      · rw [← SlotKey.eval_rename, ← m.slotKey_rename_then]
        have hinv : p.inverse.then p = GroupPerm.identity := GroupPerm.ext (fun g k => (p g).right k)
        rw [hinv, m.slotKey_rename_identity]
      · rw [← m.decodeSlot_rename hp s,
          ← m.slotRef_perm_then (InfoClosed.inverse hp.closedP) hp.closedP
            (InfoClosed.inverse hp.closedD) hp.closedD (InfoClosed.inverse hp.closedN) hp.closedN]
        have hinv : p.inverse.then p = GroupPerm.identity := GroupPerm.ext (fun g k => (p g).right k)
        rw [hinv, m.slotRef_perm_identity]
    · rintro ⟨⟨sk, sr⟩, hmem, rfl⟩
      have hfwd := hv.1 (sk, sr) hmem
      refine ⟨(sk.rename p, SlotRef.perm m.slotKeyP m.slotKeyD m.slotKeyN p sr), hfwd, ?_⟩
      apply Prod.ext
      · exact SlotKey.eval_rename m.ops p sk
      · exact m.decodeSlot_rename hp s sr

theorem liftSlot_rename {p : GroupPerm sizes} (hp : m.Preserves p) (s : m.SlotState) :
    m.liftSlot (m.renameSlotState p s) = EquivRule.renameState p (m.liftSlot s) := by
  unfold liftSlot
  rw [m.decodeState_rename hp s, SubgroupSymRule.liftState_rename m.ops hp.fixesC]

theorem maskSlotState_rename {p : GroupPerm sizes} (hp : m.Preserves p) (a : Fin ActCount) (s : m.SlotState) :
    (m.slotModel.maskPhase (m.readsPhase (m.permA p a)) (m.renameSlotState p s).1,
     m.slotModel.maskData (m.readsData (m.permA p a)) (m.renameSlotState p s).2.1,
     maskNat (m.readsNat (m.permA p a)) (m.renameSlotState p s).2.2) =
    m.renameSlotState p
      (m.slotModel.maskPhase (m.readsPhase a) s.1,
       m.slotModel.maskData (m.readsData a) s.2.1,
       maskNat (m.readsNat a) s.2.2) := by
  apply Prod.ext
  · funext i
    simp only [SlotModel.maskPhase, renameSlotState]
    have h := hp.readsPEq a (m.permP p.inverse i)
    rw [m.permP_right hp.closedP] at h
    rw [h]
  · apply Prod.ext
    · funext j
      simp only [SlotModel.maskData, renameSlotState]
      have h := hp.readsDEq a (m.permD p.inverse j)
      rw [m.permD_right hp.closedD] at h
      rw [h]
      cases m.readsData a (m.permD p.inverse j) <;> rfl
    · funext k
      simp only [maskNat, renameSlotState]
      have h := hp.readsNEq a (m.permN p.inverse k)
      rw [m.permN_right hp.closedN] at h
      rw [h]

theorem applyWrites_rename {p : GroupPerm sizes} (hp : m.Preserves p) (a : Fin ActCount)
    (s w : m.SlotState) :
    m.applyWrites (m.permA p a) (m.renameSlotState p s).1 (m.renameSlotState p s).2.1 (m.renameSlotState p s).2.2
      (m.renameSlotState p w) =
    m.renameSlotState p (m.applyWrites a s.1 s.2.1 s.2.2 w) := by
  apply Prod.ext
  · funext i
    simp only [applyWrites, renameSlotState]
    have h := hp.writesPEq a (m.permP p.inverse i)
    rw [m.permP_right hp.closedP] at h
    rw [h]
  · apply Prod.ext
    · funext j
      simp only [applyWrites, renameSlotState]
      have h := hp.writesDEq a (m.permD p.inverse j)
      rw [m.permD_right hp.closedD] at h
      rw [h]
      cases m.writesData a (m.permD p.inverse j) <;> rfl
    · funext k
      simp only [applyWrites, renameSlotState]
      have h := hp.writesNEq a (m.permN p.inverse k)
      rw [m.permN_right hp.closedN] at h
      rw [h]

theorem tauEnabled_rename {p : GroupPerm sizes} (hp : m.Preserves p)
    (t : Fin TauCount) (ht' : (m.permA p ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val < TauCount)
    (s : m.SlotState) :
    m.slotModel.tauEnabled ⟨(m.permA p ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val, ht'⟩ (m.renameSlotState p s) ↔
    m.slotModel.tauEnabled t s := by
  let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩
  let t' : Fin TauCount := ⟨(m.permA p ta).val, ht'⟩
  have hta' : m.slotModel.tauAct t' = m.permA p ta := Fin.ext rfl
  have hta : m.slotModel.tauAct t = ta := rfl
  have hmask := m.maskSlotState_rename hp ta s
  have hargs : argsEnv (A := A) (m.actArgs (m.permA p ta)) = renameEnv p (argsEnv (A := A) (m.actArgs ta)) := by
    rw [m.actArgs_permA hp ta, argsEnv_rename]
  unfold SlotModel.tauEnabled
  rw [hta', hta]
  constructor
  · rintro ⟨hgp, hng, htg⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i ph hgi
      have hgi' : m.guardPhase (m.permA p ta) (m.permP p i) = some ph := by
        rw [hp.guardPEq ta i]; exact hgi
      have hres := hgp (m.permP p i) ph hgi'
      simp only [renameSlotState, permP, permIdx_left m.slotPUnique hp.closedP] at hres
      exact hres
    · intro k
      have hres := hng (m.permN p k)
      have hleft : m.permN p.inverse (m.permN p k) = k := permIdx_left m.slotNUnique hp.closedN k
      simp only [slotModel, renameSlotState, hp.natKindEq k, hp.tauNatEq t ht' k, hleft] at hres ⊢
      exact hres
    · change evalForm m.ops
        (m.liftSlot (m.slotModel.maskPhase (m.readsPhase (m.permA p ta)) (m.renameSlotState p s).1,
                     m.slotModel.maskData (m.readsData (m.permA p ta)) (m.renameSlotState p s).2.1,
                     maskNat (m.readsNat (m.permA p ta)) (m.renameSlotState p s).2.2))
        (m.liftSlot (m.slotModel.maskPhase (m.readsPhase (m.permA p ta)) (m.renameSlotState p s).1,
                     m.slotModel.maskData (m.readsData (m.permA p ta)) (m.renameSlotState p s).2.1,
                     maskNat (m.readsNat (m.permA p ta)) (m.renameSlotState p s).2.2))
        (argsEnv (m.actArgs (m.permA p ta))) (m.tauGuardForm (m.actFam (m.permA p ta))) at htg
      rw [hp.actFamEq ta, hmask, m.liftSlot_rename hp, hargs] at htg
      exact (evalForm_equivariant p m.ops _ _ _ _).mp htg
  · rintro ⟨hgp, hng, htg⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i ph hgi
      have hgi0 : m.guardPhase ta (m.permP p.inverse i) = some ph := by
        have h := hp.guardPEq ta (m.permP p.inverse i)
        rw [m.permP_right hp.closedP] at h
        rw [← h]; exact hgi
      exact hgp (m.permP p.inverse i) ph hgi0
    · intro k
      have hres := hng (m.permN p.inverse k)
      have hnkEq : m.natMeasureKind k = m.natMeasureKind (m.permN p.inverse k) := by
        have h := hp.natKindEq (m.permN p.inverse k)
        rw [m.permN_right hp.closedN] at h
        exact h
      have htoEq : m.tauNatOp t' k = m.tauNatOp t (m.permN p.inverse k) := by
        have h := hp.tauNatEq t ht' (m.permN p.inverse k)
        rw [m.permN_right hp.closedN] at h
        exact h
      simp only [slotModel, renameSlotState] at hres ⊢
      rw [hnkEq, htoEq]
      exact hres
    · change evalForm m.ops
        (m.liftSlot (m.slotModel.maskPhase (m.readsPhase (m.permA p ta)) (m.renameSlotState p s).1,
                     m.slotModel.maskData (m.readsData (m.permA p ta)) (m.renameSlotState p s).2.1,
                     maskNat (m.readsNat (m.permA p ta)) (m.renameSlotState p s).2.2))
        (m.liftSlot (m.slotModel.maskPhase (m.readsPhase (m.permA p ta)) (m.renameSlotState p s).1,
                     m.slotModel.maskData (m.readsData (m.permA p ta)) (m.renameSlotState p s).2.1,
                     maskNat (m.readsNat (m.permA p ta)) (m.renameSlotState p s).2.2))
        (argsEnv (m.actArgs (m.permA p ta))) (m.tauGuardForm (m.actFam (m.permA p ta)))
      rw [hp.actFamEq ta, hmask, m.liftSlot_rename hp, hargs]
      exact (evalForm_equivariant p m.ops _ _ _ _).mpr htg

private theorem phaseExpr_eval_congr {PhaseCount : Nat} {c1 c2 : Nat → Prop}
    (h : ∀ cid, c1 cid ↔ c2 cid) (e : PhaseExpr PhaseCount) :
    e.eval c1 = e.eval c2 := by
  induction e with
  | const _ => rfl
  | ite cid yes no ihy ihn =>
    simp only [PhaseExpr.eval, ihy, ihn]
    by_cases hc : c1 cid
    · have hc2 : c2 cid := (h cid).mp hc
      simp [hc, hc2]
    · have hc2 : ¬ c2 cid := fun x => hc ((h cid).mpr x)
      simp [hc, hc2]

theorem tauApply_rename {p : GroupPerm sizes} (hp : m.Preserves p)
    (t : Fin TauCount) (ht' : (m.permA p ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val < TauCount)
    (s : m.SlotState) :
    m.slotModel.tauApply ⟨(m.permA p ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val, ht'⟩ (m.renameSlotState p s) =
    m.renameSlotState p (m.slotModel.tauApply t s) := by
  let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩
  let t' : Fin TauCount := ⟨(m.permA p ta).val, ht'⟩
  have hmask := m.maskSlotState_rename hp ta s
  have hargs : argsEnv (A := A) (m.actArgs (m.permA p ta)) = renameEnv p (argsEnv (A := A) (m.actArgs ta)) := by
    rw [m.actArgs_permA hp ta, argsEnv_rename]
  apply Prod.ext
  · funext i
    simp only [SlotModel.tauApply, renameSlotState]
    have hw : m.writesPhase (m.permA p ta) i = m.writesPhase ta (m.permP p.inverse i) := by
      have h := hp.writesPEq ta (m.permP p.inverse i)
      rw [m.permP_right hp.closedP] at h
      exact h
    have hpe : m.tauPhaseExpr t' i = m.tauPhaseExpr t (m.permP p.inverse i) := by
      have h := hp.tauPhaseEq t ht' (m.permP p.inverse i)
      rw [m.permP_right hp.closedP] at h
      exact h
    change (if m.writesPhase (m.permA p ta) i = true then
        (m.tauPhaseExpr t' i).eval (fun cid =>
          evalForm m.ops
            (m.liftSlot (m.slotModel.maskPhase (m.readsPhase (m.permA p ta)) (m.renameSlotState p s).1,
                         m.slotModel.maskData (m.readsData (m.permA p ta)) (m.renameSlotState p s).2.1,
                         maskNat (m.readsNat (m.permA p ta)) (m.renameSlotState p s).2.2))
            (m.liftSlot (m.slotModel.maskPhase (m.readsPhase (m.permA p ta)) (m.renameSlotState p s).1,
                         m.slotModel.maskData (m.readsData (m.permA p ta)) (m.renameSlotState p s).2.1,
                         maskNat (m.readsNat (m.permA p ta)) (m.renameSlotState p s).2.2))
            (argsEnv (m.actArgs (m.permA p ta))) (m.tauCondForm (m.actFam (m.permA p ta)) cid))
      else s.1 (m.permP p.inverse i)) =
      (if m.writesPhase ta (m.permP p.inverse i) = true then
        (m.tauPhaseExpr t (m.permP p.inverse i)).eval (fun cid =>
          evalForm m.ops
            (m.liftSlot (m.slotModel.maskPhase (m.readsPhase ta) s.1,
                         m.slotModel.maskData (m.readsData ta) s.2.1,
                         maskNat (m.readsNat ta) s.2.2))
            (m.liftSlot (m.slotModel.maskPhase (m.readsPhase ta) s.1,
                         m.slotModel.maskData (m.readsData ta) s.2.1,
                         maskNat (m.readsNat ta) s.2.2))
            (argsEnv (m.actArgs ta)) (m.tauCondForm (m.actFam ta) cid))
      else s.1 (m.permP p.inverse i))
    rw [hw, hpe]
    by_cases hwt : m.writesPhase ta (m.permP p.inverse i) = true
    · simp only [hwt, ↓reduceIte]
      apply phaseExpr_eval_congr
      intro cid
      rw [hp.actFamEq ta, hmask, m.liftSlot_rename hp, hargs]
      exact evalForm_equivariant p m.ops _ _ _ _
    · simp [hwt]
  · apply Prod.ext
    · funext j
      simp only [SlotModel.tauApply, renameSlotState]
      have hw : m.writesData (m.permA p ta) j = m.writesData ta (m.permD p.inverse j) := by
        have h := hp.writesDEq ta (m.permD p.inverse j)
        rw [m.permD_right hp.closedD] at h
        exact h
      have hblk : m.slotBlockD j = m.slotBlockD (m.permD p.inverse j) := by
        have h := hp.blockDEq (m.permD p.inverse j)
        rw [m.permD_right hp.closedD] at h
        exact h
      change (if m.writesData (m.permA p ta) j = true then
          evalExpr m.ops
            (m.liftSlot (m.slotModel.maskPhase (m.readsPhase (m.permA p ta)) (m.renameSlotState p s).1,
                         m.slotModel.maskData (m.readsData (m.permA p ta)) (m.renameSlotState p s).2.1,
                         maskNat (m.readsNat (m.permA p ta)) (m.renameSlotState p s).2.2))
            (m.liftSlot (m.slotModel.maskPhase (m.readsPhase (m.permA p ta)) (m.renameSlotState p s).1,
                         m.slotModel.maskData (m.readsData (m.permA p ta)) (m.renameSlotState p s).2.1,
                         maskNat (m.readsNat (m.permA p ta)) (m.renameSlotState p s).2.2))
            (argsEnv (m.actArgs (m.permA p ta))) (m.tauDataExpr (m.actFam (m.permA p ta)) (m.slotBlockD j))
        else renameVal p (s.2.1 (m.permD p.inverse j))) =
        renameVal p (if m.writesData ta (m.permD p.inverse j) = true then
          evalExpr m.ops
            (m.liftSlot (m.slotModel.maskPhase (m.readsPhase ta) s.1,
                         m.slotModel.maskData (m.readsData ta) s.2.1,
                         maskNat (m.readsNat ta) s.2.2))
            (m.liftSlot (m.slotModel.maskPhase (m.readsPhase ta) s.1,
                         m.slotModel.maskData (m.readsData ta) s.2.1,
                         maskNat (m.readsNat ta) s.2.2))
            (argsEnv (m.actArgs ta)) (m.tauDataExpr (m.actFam ta) (m.slotBlockD (m.permD p.inverse j)))
        else s.2.1 (m.permD p.inverse j))
      rw [hw, hblk]
      by_cases hwt : m.writesData ta (m.permD p.inverse j) = true
      · simp only [hwt, ↓reduceIte, hp.actFamEq ta, hmask, m.liftSlot_rename hp, hargs]
        exact evalExpr_equivariant p m.ops _ _ _ _
      · simp [hwt]
    · funext k
      simp only [SlotModel.tauApply, renameSlotState]
      have hw : m.writesNat (m.permA p ta) k = m.writesNat ta (m.permN p.inverse k) := by
        have h := hp.writesNEq ta (m.permN p.inverse k)
        rw [m.permN_right hp.closedN] at h
        exact h
      have hhr : m.readsNat (m.permA p ta) k = m.readsNat ta (m.permN p.inverse k) := by
        have h := hp.readsNEq ta (m.permN p.inverse k)
        rw [m.permN_right hp.closedN] at h
        exact h
      have hop : m.tauNatOp t' k = m.tauNatOp t (m.permN p.inverse k) := by
        have h := hp.tauNatEq t ht' (m.permN p.inverse k)
        rw [m.permN_right hp.closedN] at h
        exact h
      have hblk : m.slotBlockN k = m.slotBlockN (m.permN p.inverse k) := by
        have h := hp.blockNEq (m.permN p.inverse k)
        rw [m.permN_right hp.closedN] at h
        exact h
      change (if m.writesNat (m.permA p ta) k = true then
          match m.tauNatOp t' k with
          | .keep => s.2.2 (m.permN p.inverse k)
          | .dec delta => (if m.readsNat (m.permA p ta) k then s.2.2 (m.permN p.inverse k) else 0) - delta
          | .inc delta => (if m.readsNat (m.permA p ta) k then s.2.2 (m.permN p.inverse k) else 0) + delta
          | .other => valToNat (evalExpr m.ops
              (m.liftSlot (m.slotModel.maskPhase (m.readsPhase (m.permA p ta)) (m.renameSlotState p s).1,
                           m.slotModel.maskData (m.readsData (m.permA p ta)) (m.renameSlotState p s).2.1,
                           maskNat (m.readsNat (m.permA p ta)) (m.renameSlotState p s).2.2))
              (m.liftSlot (m.slotModel.maskPhase (m.readsPhase (m.permA p ta)) (m.renameSlotState p s).1,
                           m.slotModel.maskData (m.readsData (m.permA p ta)) (m.renameSlotState p s).2.1,
                           maskNat (m.readsNat (m.permA p ta)) (m.renameSlotState p s).2.2))
              (argsEnv (m.actArgs (m.permA p ta))) (m.tauNatOtherExpr (m.actFam (m.permA p ta)) (m.slotBlockN k)))
        else s.2.2 (m.permN p.inverse k)) =
        (if m.writesNat ta (m.permN p.inverse k) = true then
          match m.tauNatOp t (m.permN p.inverse k) with
          | .keep => s.2.2 (m.permN p.inverse k)
          | .dec delta => (if m.readsNat ta (m.permN p.inverse k) then s.2.2 (m.permN p.inverse k) else 0) - delta
          | .inc delta => (if m.readsNat ta (m.permN p.inverse k) then s.2.2 (m.permN p.inverse k) else 0) + delta
          | .other => valToNat (evalExpr m.ops
              (m.liftSlot (m.slotModel.maskPhase (m.readsPhase ta) s.1,
                           m.slotModel.maskData (m.readsData ta) s.2.1,
                           maskNat (m.readsNat ta) s.2.2))
              (m.liftSlot (m.slotModel.maskPhase (m.readsPhase ta) s.1,
                           m.slotModel.maskData (m.readsData ta) s.2.1,
                           maskNat (m.readsNat ta) s.2.2))
              (argsEnv (m.actArgs ta)) (m.tauNatOtherExpr (m.actFam ta) (m.slotBlockN (m.permN p.inverse k))))
        else s.2.2 (m.permN p.inverse k))
      rw [hw, hhr, hop, hblk]
      by_cases hwt : m.writesNat ta (m.permN p.inverse k) = true
      · simp only [hwt, ↓reduceIte]
        cases m.tauNatOp t (m.permN p.inverse k) with
        | keep => rfl
        | dec _ => rfl
        | inc _ => rfl
        | other =>
          rw [hp.actFamEq ta, hmask, m.liftSlot_rename hp, hargs, evalExpr_equivariant, valToNat_rename]
      · simp [hwt]

theorem tauAll_rename {p : GroupPerm sizes} (hp : GeneratedMem gens p) (s u : m.SlotState)
    (hta : m.slotModel.tauAll s u) :
    m.slotModel.tauAll (m.renameSlotState p s) (m.renameSlotState p u) := by
  have hpr := m.preserves_generated hp
  rcases hta with ⟨t, hen, rfl⟩
  have ht' : (m.permA p ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val < TauCount :=
    (hpr.tauIff _).mpr t.isLt
  refine ⟨⟨(m.permA p ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.tauLe⟩).val, ht'⟩,
    (m.tauEnabled_rename hpr t ht' s).mpr hen, ?_⟩
  exact (m.tauApply_rename hpr t ht' s).symm

theorem next_rename {p : GroupPerm sizes} (hp : GeneratedMem gens p) (s t : m.SlotState)
    (hstep : m.slotModel.concrete.next s t) :
    m.slotModel.concrete.next (m.renameSlotState p s) (m.renameSlotState p t) := by
  have hpr := m.preserves_generated hp
  rcases hstep with ⟨a, hact⟩
  refine ⟨m.permA p a, ?_⟩
  unfold SlotModel.actionStep at hact ⊢
  by_cases hlt : a.val < TauCount
  · have hlt' : (m.permA p a).val < TauCount := (hpr.tauIff a).mpr hlt
    simp only [hlt, hlt', ↓reduceDIte] at hact ⊢
    rcases hact with ⟨hen, rfl⟩
    let t0 : Fin TauCount := ⟨a.val, hlt⟩
    have htaEq : (⟨t0.val, Nat.lt_of_lt_of_le t0.isLt m.tauLe⟩ : Fin ActCount) = a := Fin.ext rfl
    have ht' : (m.permA p ⟨t0.val, Nat.lt_of_lt_of_le t0.isLt m.tauLe⟩).val < TauCount := by
      rw [htaEq]; exact hlt'
    have hfin : (⟨(m.permA p a).val, hlt'⟩ : Fin TauCount) =
        ⟨(m.permA p ⟨t0.val, Nat.lt_of_lt_of_le t0.isLt m.tauLe⟩).val, ht'⟩ := by
      apply Fin.ext; simp [htaEq]
    rw [hfin]
    exact ⟨(m.tauEnabled_rename hpr t0 ht' s).mpr hen, (m.tauApply_rename hpr t0 ht' s).symm⟩
  · have hlt' : ¬ (m.permA p a).val < TauCount := fun x => hlt ((hpr.tauIff a).mp x)
    simp only [hlt, hlt', ↓reduceDIte] at hact ⊢
    rcases hact with ⟨w, hgp, hguard, ht_def⟩
    refine ⟨m.renameSlotState p w, ?_, ?_, ?_⟩
    · intro i ph hgi
      have hgi0 : m.guardPhase a (m.permP p.inverse i) = some ph := by
        have h := hpr.guardPEq a (m.permP p.inverse i)
        rw [m.permP_right hpr.closedP] at h
        rw [← h]; exact hgi
      exact hgp (m.permP p.inverse i) ph hgi0
    · have hmask := m.maskSlotState_rename hpr a s
      have hargs : argsEnv (A := A) (m.actArgs (m.permA p a)) = renameEnv p (argsEnv (A := A) (m.actArgs a)) := by
        rw [m.actArgs_permA hpr a, argsEnv_rename]
      change evalForm m.ops
        (m.liftSlot (m.slotModel.maskPhase (m.readsPhase (m.permA p a)) (m.renameSlotState p s).1,
                     m.slotModel.maskData (m.readsData (m.permA p a)) (m.renameSlotState p s).2.1,
                     maskNat (m.readsNat (m.permA p a)) (m.renameSlotState p s).2.2))
        (m.liftSlot (m.applyWrites (m.permA p a)
          (m.slotModel.maskPhase (m.readsPhase (m.permA p a)) (m.renameSlotState p s).1)
          (m.slotModel.maskData (m.readsData (m.permA p a)) (m.renameSlotState p s).2.1)
          (maskNat (m.readsNat (m.permA p a)) (m.renameSlotState p s).2.2)
          (m.renameSlotState p w)))
        (argsEnv (m.actArgs (m.permA p a))) (m.actForm (m.actFam (m.permA p a)))
      have h1 : (m.slotModel.maskPhase (m.readsPhase (m.permA p a)) (m.renameSlotState p s).1,
                 m.slotModel.maskData (m.readsData (m.permA p a)) (m.renameSlotState p s).2.1,
                 maskNat (m.readsNat (m.permA p a)) (m.renameSlotState p s).2.2) =
          m.renameSlotState p (m.slotModel.maskPhase (m.readsPhase a) s.1,
                               m.slotModel.maskData (m.readsData a) s.2.1,
                               maskNat (m.readsNat a) s.2.2) := hmask
      have hp1 : m.slotModel.maskPhase (m.readsPhase (m.permA p a)) (m.renameSlotState p s).1 =
          (m.renameSlotState p (m.slotModel.maskPhase (m.readsPhase a) s.1,
                                m.slotModel.maskData (m.readsData a) s.2.1,
                                maskNat (m.readsNat a) s.2.2)).1 := congrArg Prod.fst h1
      have hd1 : m.slotModel.maskData (m.readsData (m.permA p a)) (m.renameSlotState p s).2.1 =
          (m.renameSlotState p (m.slotModel.maskPhase (m.readsPhase a) s.1,
                                m.slotModel.maskData (m.readsData a) s.2.1,
                                maskNat (m.readsNat a) s.2.2)).2.1 := congrArg (fun x => x.2.1) h1
      have hn1 : maskNat (m.readsNat (m.permA p a)) (m.renameSlotState p s).2.2 =
          (m.renameSlotState p (m.slotModel.maskPhase (m.readsPhase a) s.1,
                                m.slotModel.maskData (m.readsData a) s.2.1,
                                maskNat (m.readsNat a) s.2.2)).2.2 := congrArg (fun x => x.2.2) h1
      rw [hpr.actFamEq a, hp1, hd1, hn1, m.applyWrites_rename hpr a, ← h1, hmask,
        m.liftSlot_rename hpr, m.liftSlot_rename hpr, hargs]
      exact (evalForm_equivariant p m.ops _ _ _ _).mpr hguard
    · rw [ht_def]
      apply Prod.ext
      · funext i
        have hw : m.writesPhase (m.permA p a) i = m.writesPhase a (m.permP p.inverse i) := by
          have h := hpr.writesPEq a (m.permP p.inverse i)
          rw [m.permP_right hpr.closedP] at h
          exact h
        change (if m.writesPhase a (m.permP p.inverse i) = true then w.1 (m.permP p.inverse i) else s.1 (m.permP p.inverse i)) =
          (if m.writesPhase (m.permA p a) i = true then w.1 (m.permP p.inverse i) else s.1 (m.permP p.inverse i))
        rw [hw]
      · apply Prod.ext
        · funext j
          have hw : m.writesData (m.permA p a) j = m.writesData a (m.permD p.inverse j) := by
            have h := hpr.writesDEq a (m.permD p.inverse j)
            rw [m.permD_right hpr.closedD] at h
            exact h
          change renameVal p (if m.writesData a (m.permD p.inverse j) = true then w.2.1 (m.permD p.inverse j) else s.2.1 (m.permD p.inverse j)) =
            (if m.writesData (m.permA p a) j = true then renameVal p (w.2.1 (m.permD p.inverse j)) else renameVal p (s.2.1 (m.permD p.inverse j)))
          rw [hw]
          cases m.writesData a (m.permD p.inverse j) <;> rfl
        · funext k
          have hw : m.writesNat (m.permA p a) k = m.writesNat a (m.permN p.inverse k) := by
            have h := hpr.writesNEq a (m.permN p.inverse k)
            rw [m.permN_right hpr.closedN] at h
            exact h
          change (if m.writesNat a (m.permN p.inverse k) = true then w.2.2 (m.permN p.inverse k) else s.2.2 (m.permN p.inverse k)) =
            (if m.writesNat (m.permA p a) k = true then w.2.2 (m.permN p.inverse k) else s.2.2 (m.permN p.inverse k))
          rw [hw]

theorem safe_rename {p : GroupPerm sizes} (hp : GeneratedMem gens p) (s : m.SlotState) :
    m.slotModel.concrete.safe (m.renameSlotState p s) ↔ m.slotModel.concrete.safe s := by
  have hpr := m.preserves_generated hp
  have hobs : m.obsSlotState
      (fun i => m.obsPhaseClass i ((m.renameSlotState p s).1 i))
      (m.slotModel.maskData m.obsData (m.renameSlotState p s).2.1)
      (maskNat m.obsNat (m.renameSlotState p s).2.2) =
    m.renameSlotState p (m.obsSlotState
      (fun i => m.obsPhaseClass i (s.1 i))
      (m.slotModel.maskData m.obsData s.2.1)
      (maskNat m.obsNat s.2.2)) := by
    apply Prod.ext
    · funext i
      simp only [obsSlotState, renameSlotState]
      have hcls : ∀ ph, m.obsPhaseClass i ph = m.obsPhaseClass (m.permP p.inverse i) ph := by
        intro ph
        have h := hpr.obsPhaseEq (m.permP p.inverse i) ph
        rw [m.permP_right hpr.closedP] at h
        exact h
      unfold obsClassRep
      simp only [hcls]
    · apply Prod.ext
      · funext j
        simp only [obsSlotState, SlotModel.maskData, renameSlotState]
        have h := hpr.obsDataEq (m.permD p.inverse j)
        rw [m.permD_right hpr.closedD] at h
        rw [h]
        cases m.obsData (m.permD p.inverse j) <;> rfl
      · funext k
        simp only [obsSlotState, maskNat, renameSlotState]
        have h := hpr.obsNatEq (m.permN p.inverse k)
        rw [m.permN_right hpr.closedN] at h
        rw [h]
  have hnil : argsEnv (A := A) (sizes := sizes) [] = renameEnv p (argsEnv (A := A) (sizes := sizes) []) := by
    funext i; rfl
  change evalForm m.ops
      (m.liftSlot (m.obsSlotState
        (fun i => m.obsPhaseClass i ((m.renameSlotState p s).1 i))
        (m.slotModel.maskData m.obsData (m.renameSlotState p s).2.1)
        (maskNat m.obsNat (m.renameSlotState p s).2.2)))
      (m.liftSlot (m.obsSlotState
        (fun i => m.obsPhaseClass i ((m.renameSlotState p s).1 i))
        (m.slotModel.maskData m.obsData (m.renameSlotState p s).2.1)
        (maskNat m.obsNat (m.renameSlotState p s).2.2))) (argsEnv []) m.obsForm ↔ _
  rw [hobs, m.liftSlot_rename hpr, hnil]
  exact evalForm_equivariant p m.ops _ _ _ _

theorem measure_rename {p : GroupPerm sizes} (hp : GeneratedMem gens p) (s : m.SlotState) :
    m.slotModel.measure (m.renameSlotState p s) = m.slotModel.measure s := by
  have hpr := m.preserves_generated hp
  unfold SlotModel.measure
  have h1 : foldlAdd (fun i => m.phaseRank i ((m.renameSlotState p s).1 i)) (List.finRange PCount) =
      foldlAdd (fun i => m.phaseRank i (s.1 i)) (List.finRange PCount) := by
    have hfun : (fun i => m.phaseRank i ((m.renameSlotState p s).1 i)) =
        (fun i => (fun j => m.phaseRank j (s.1 j)) (m.permP p.inverse i)) := by
      funext i
      simp only [renameSlotState]
      have h := hpr.phaseRankEq (m.permP p.inverse i) (s.1 (m.permP p.inverse i))
      rw [m.permP_right hpr.closedP] at h
      exact h
    rw [hfun]
    exact foldlAdd_fin_bij (m.permP p.inverse) (m.permP p)
      (m.permP_right hpr.closedP) (permIdx_left m.slotPUnique hpr.closedP) (fun j => m.phaseRank j (s.1 j))
  have h2 : foldlAdd (fun k => (m.natMeasureKind k).eval ((m.renameSlotState p s).2.2 k)) (List.finRange NCount) =
      foldlAdd (fun k => (m.natMeasureKind k).eval (s.2.2 k)) (List.finRange NCount) := by
    have hfun : (fun k => (m.natMeasureKind k).eval ((m.renameSlotState p s).2.2 k)) =
        (fun k => (fun j => (m.natMeasureKind j).eval (s.2.2 j)) (m.permN p.inverse k)) := by
      funext k
      simp only [renameSlotState]
      have h := hpr.natKindEq (m.permN p.inverse k)
      rw [m.permN_right hpr.closedN] at h
      rw [h]
    rw [hfun]
    exact foldlAdd_fin_bij (m.permN p.inverse) (m.permN p)
      (m.permN_right hpr.closedN) (permIdx_left m.slotNUnique hpr.closedN) (fun j => (m.natMeasureKind j).eval (s.2.2 j))
  change foldlAdd (fun i => m.phaseRank i ((m.renameSlotState p s).1 i)) (List.finRange PCount) +
      foldlAdd (fun k => (m.natMeasureKind k).eval ((m.renameSlotState p s).2.2 k)) (List.finRange NCount) =
      foldlAdd (fun i => m.phaseRank i (s.1 i)) (List.finRange PCount) +
      foldlAdd (fun k => (m.natMeasureKind k).eval (s.2.2 k)) (List.finRange NCount)
  rw [h1, h2]

def unconstrainedSystem : ConstrainedSystem m.SlotState where
  toSystem := m.slotModel.concrete
  initSafe _ := True
  constraint _ := True
  actionConstraint _ _ := True
  actionSafe _ _ := True

/-- Subgroup orbit quotient on `SlotState` under `generatedSubgroup gens`. -/
def orbitQuotient : OrbitQuotient sizes m.SlotState where
  subgroup := generatedSubgroup gens
  system := m.unconstrainedSystem
  rename := m.renameSlotState
  rename_identity := m.renameSlotState_identity
  rename_then := m.renameSlotState_then
  rename_inverse := m.renameSlotState_inverse
  next_rename := fun _ hp s t h => m.next_rename hp s t h
  safe_rename := fun _ hp s => m.safe_rename hp s
  initSafe_rename := fun _ _ _ => Iff.rfl
  constraint_rename := fun _ _ _ => Iff.rfl
  actionConstraint_rename := fun _ _ _ _ => Iff.rfl
  actionSafe_rename := fun _ _ _ _ => Iff.rfl

def concrete : System m.SlotState := m.slotModel.concrete
def intermediate : System (Quotient m.orbitQuotient.setoid) := m.orbitQuotient.reduced
def symProject (s : m.SlotState) : Quotient m.orbitQuotient.setoid := m.orbitQuotient.symProject s
def reduced (rep : Quotient m.orbitQuotient.setoid → m.SlotState) : System (Quotient m.orbitQuotient.setoid) :=
  ConfluenceRule.reduced m.intermediate (tauPrioQ m.orbitQuotient m.slotModel.tauPrio rep)

theorem symmetry_certificate : Certificate m.concrete m.intermediate m.symProject :=
  m.orbitQuotient.symmetry_certificate

theorem confluence_quotient_certificate
    (rep : Quotient m.orbitQuotient.setoid → m.SlotState)
    (hrep : ∀ q, m.symProject (rep q) = q) :
    ConfluenceCert m.intermediate
      (tauAllQ m.orbitQuotient m.slotModel.tauAll)
      (tauPrioQ m.orbitQuotient m.slotModel.tauPrio rep)
      (measureQ m.orbitQuotient m.slotModel.measure (fun _ hp s => m.measure_rename hp s)) :=
  confluence_on_orbit_quotient m.orbitQuotient m.slotModel.certificate
    (fun _ hp s u h => m.tauAll_rename hp s u h)
    (fun _ hp s => m.measure_rename hp s)
    rep hrep

theorem optimization_correct
    (rep : Quotient m.orbitQuotient.setoid → m.SlotState)
    (hrep : ∀ q, m.symProject (rep q) = q) :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ q, Reachable (m.reduced rep) q → (m.reduced rep).safe q) :=
  composed_safety_iff m.orbitQuotient m.slotModel.certificate
    (fun _ hp s u h => m.tauAll_rename hp s u h)
    (fun _ hp s => m.measure_rename hp s)
    rep hrep

theorem specification_correct
    (rep : Quotient m.orbitQuotient.setoid → m.SlotState)
    (hrep : ∀ q, m.symProject (rep q) = q) :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ q, Reachable (withStuttering (m.reduced rep)) q → (m.reduced rep).safe q) :=
  composed_specification_iff m.orbitQuotient m.slotModel.certificate
    (fun _ hp s u h => m.tauAll_rename hp s u h)
    (fun _ hp s => m.measure_rename hp s)
    rep hrep

theorem counterexample_lifts
    (rep : Quotient m.orbitQuotient.setoid → m.SlotState)
    (hrep : ∀ q, m.symProject (rep q) = q)
    {q : Quotient m.orbitQuotient.setoid}
    (hq : Reachable (m.reduced rep) q) (bad : ¬ (m.reduced rep).safe q) :
    ∃ s, Reachable m.concrete s ∧ m.symProject s = q ∧ ¬ m.concrete.safe s :=
  composed_counterexample_lifts m.orbitQuotient m.slotModel.certificate
    (fun _ hp s u h => m.tauAll_rename hp s u h)
    (fun _ hp s => m.measure_rename hp s)
    rep hrep hq bad

theorem deadlock_preserved
    (rep : Quotient m.orbitQuotient.setoid → m.SlotState)
    (hrep : ∀ q, m.symProject (rep q) = q) :
    (∃ s, Reachable m.concrete s ∧ ¬ ∃ t, m.concrete.next s t) ↔
    (∃ q, Reachable (m.reduced rep) q ∧ ¬ ∃ r, (m.reduced rep).next q r) :=
  composed_deadlock_iff m.orbitQuotient m.slotModel.certificate
    (fun _ hp s u h => m.tauAll_rename hp s u h)
    (fun _ hp s => m.measure_rename hp s)
    rep hrep

theorem orbit_key_equivalent (a b : m.SlotState) :
    m.symProject a = m.symProject b ↔ m.orbitQuotient.Orbit a b :=
  m.orbitQuotient.orbit_key_equivalent a b

end Model
end
end TlxOptimization.ConfluenceSymRule

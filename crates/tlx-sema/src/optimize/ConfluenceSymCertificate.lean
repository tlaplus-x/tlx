/- Composition of well-founded tau-confluence action prioritization
   (`ConfluenceCertificate.lean`) with full-product and constant-stabilizing
   subgroup symmetry (`EquivSymCertificate.lean`, `OrbitQuotient.lean`,
   `SubgroupSymCertificate.lean`) over `SlotState`, with zero unproved bridge
   premises. -/
set_option autoImplicit false
namespace TlxOptimization.ConfluenceSymRule
open TlxOptimization ConfluenceRule EquivRule SubgroupSymRule

/- ===========================================================================
   1. Abstract Lifting of Well-Founded Confluence onto `EquivRule.OrbitQuotient`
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

end
end AbstractQuotient

/- ===========================================================================
   2. Generic Indexed-Family Permutation Helpers (Shared by P/D/N/Act)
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
   3. Slot Layout, `MapKey`, `VarLayout`, and `permEquivOk`
   =========================================================================== -/

inductive SlotRef (PCount DCount NCount : Nat) where
  | phase (i : Fin PCount)
  | data (j : Fin DCount)
  | nat (k : Fin NCount)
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

inductive VarLayout {d : Nat} (sizes : Fin d → Nat) (PCount DCount NCount : Nat) where
  | scalar (slot : SlotRef PCount DCount NCount)
  | map (entries : List (MapKey sizes × SlotRef PCount DCount NCount))

def permSlotRef {d PCount DCount NCount : Nat} {sizes : Fin d → Nat}
    (phaseInfo : Fin PCount → Option (KeyTag sizes))
    (dataInfo : Fin DCount → Option (KeyTag sizes))
    (natInfo : Fin NCount → Option (KeyTag sizes))
    (p : GroupPerm sizes) : SlotRef PCount DCount NCount → SlotRef PCount DCount NCount
  | .phase i => .phase (permIdx phaseInfo p i)
  | .data j => .data (permIdx dataInfo p j)
  | .nat k => .nat (permIdx natInfo p k)

def varLayoutClosedByPerm {d PCount DCount NCount : Nat} {sizes : Fin d → Nat}
    (phaseInfo : Fin PCount → Option (KeyTag sizes))
    (dataInfo : Fin DCount → Option (KeyTag sizes))
    (natInfo : Fin NCount → Option (KeyTag sizes))
    (vl : VarLayout sizes PCount DCount NCount) (p : GroupPerm sizes) : Bool :=
  match vl with
  | .scalar (.phase i) => (phaseInfo i).isNone
  | .scalar (.data j) => (dataInfo j).isNone
  | .scalar (.nat k) => (natInfo k).isNone
  | .map entries =>
    entries.all fun entry =>
      entries.any fun entry' =>
        decide (entry'.1 = entry.1.rename p) &&
        decide (entry'.2 = permSlotRef phaseInfo dataInfo natInfo p entry.2)

def VarLayoutClosed {d PCount DCount NCount : Nat} {sizes : Fin d → Nat}
    (phaseInfo : Fin PCount → Option (KeyTag sizes))
    (dataInfo : Fin DCount → Option (KeyTag sizes))
    (natInfo : Fin NCount → Option (KeyTag sizes))
    (vl : VarLayout sizes PCount DCount NCount) (p : GroupPerm sizes) : Prop :=
  match vl with
  | .scalar (.phase i) => phaseInfo i = none
  | .scalar (.data j) => dataInfo j = none
  | .scalar (.nat k) => natInfo k = none
  | .map entries =>
    ∀ entry ∈ entries, (entry.1.rename p, permSlotRef phaseInfo dataInfo natInfo p entry.2) ∈ entries

theorem varLayoutClosedByPerm_sound {d PCount DCount NCount : Nat} {sizes : Fin d → Nat}
    {phaseInfo : Fin PCount → Option (KeyTag sizes)}
    {dataInfo : Fin DCount → Option (KeyTag sizes)}
    {natInfo : Fin NCount → Option (KeyTag sizes)}
    {vl : VarLayout sizes PCount DCount NCount} {p : GroupPerm sizes}
    (h : varLayoutClosedByPerm phaseInfo dataInfo natInfo vl p = true) :
    VarLayoutClosed phaseInfo dataInfo natInfo vl p := by
  cases vl with
  | scalar sr => cases sr <;> exact Option.isNone_iff_eq_none.mp h
  | map entries =>
    intro entry hent
    obtain ⟨entry', hent', hmatch⟩ := List.any_eq_true.mp (List.all_eq_true.mp h entry hent)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
    have heq : (entry.1.rename p, permSlotRef phaseInfo dataInfo natInfo p entry.2) = entry' :=
      Prod.ext hmatch.1.symm hmatch.2.symm
    rw [heq]; exact hent'

def permEquivOk {d VarCount PCount PhaseCount DCount NCount ActCount TauCount : Nat}
    {sizes : Fin d → Nat}
    (spec : SlotSpec PCount PhaseCount DCount NCount ActCount TauCount)
    (phaseInfo : Fin PCount → Option (KeyTag sizes))
    (dataInfo : Fin DCount → Option (KeyTag sizes))
    (natInfo : Fin NCount → Option (KeyTag sizes))
    (actInfo : Fin ActCount → Option (KeyTag sizes))
    (varLayout : Fin VarCount → VarLayout sizes PCount DCount NCount)
    (phaseAtomId : Fin PCount → Fin PhaseCount → Option Nat)
    (actFormId : Fin ActCount → Nat)
    (tauGuardId : Fin TauCount → Nat)
    (tauCondId : Fin TauCount → Nat → Nat)
    (tauDataId : Fin TauCount → Fin DCount → Nat)
    (tauNatId : Fin TauCount → Fin NCount → Nat)
    (p : GroupPerm sizes) : Bool :=
  let pP := permIdx phaseInfo p
  let pD := permIdx dataInfo p
  let pN := permIdx natInfo p
  let pA := permIdx actInfo p
  let closedOk := infoClosedByPerm actInfo p && infoClosedByPerm actInfo p.inverse
  let layoutOk :=
    finAll VarCount fun v =>
      varLayoutClosedByPerm phaseInfo dataInfo natInfo (varLayout v) p &&
      varLayoutClosedByPerm phaseInfo dataInfo natInfo (varLayout v) p.inverse
  let slotOk :=
    finAll PCount (fun i => finAll PhaseCount (fun ph =>
      decide (phaseAtomId (pP i) ph = phaseAtomId i ph) &&
      decide (spec.phaseRank (pP i) ph = spec.phaseRank i ph) &&
      decide (spec.obsPhaseClass (pP i) ph = spec.obsPhaseClass i ph))) &&
    finAll DCount (fun j => decide (spec.obsData (pD j) = spec.obsData j)) &&
    finAll NCount (fun k =>
      decide (spec.natMeasureKind (pN k) = spec.natMeasureKind k) &&
      decide (spec.obsNat (pN k) = spec.obsNat k))
  let actOk :=
    finAll ActCount fun a =>
      let a' := pA a
      decide (decide (a'.val < TauCount) = decide (a.val < TauCount)) &&
      decide (actFormId a' = actFormId a) &&
      finAll PCount (fun i =>
        decide (spec.readsPhase a' (pP i) = spec.readsPhase a i) &&
        decide (spec.writesPhase a' (pP i) = spec.writesPhase a i) &&
        decide (spec.guardPhase a' (pP i) = spec.guardPhase a i)) &&
      finAll DCount (fun j =>
        decide (spec.readsData a' (pD j) = spec.readsData a j) &&
        decide (spec.writesData a' (pD j) = spec.writesData a j)) &&
      finAll NCount (fun k =>
        decide (spec.readsNat a' (pN k) = spec.readsNat a k) &&
        decide (spec.writesNat a' (pN k) = spec.writesNat a k))
  let tauOk :=
    finAll TauCount fun t =>
      let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt spec.tauLe⟩
      if h : (pA ta).val < TauCount then
        let t' : Fin TauCount := ⟨(pA ta).val, h⟩
        decide (tauGuardId t' = tauGuardId t) &&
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
          else true)
      else false
  closedOk && layoutOk && slotOk && actOk && tauOk

def phaseExprTargetsValid {PCount PhaseCount : Nat}
    (phaseAtomId : Fin PCount → Fin PhaseCount → Option Nat)
    (i : Fin PCount) : PhaseExpr PhaseCount → Bool
  | .const ph => (phaseAtomId i ph).isSome
  | .ite _ yes no => phaseExprTargetsValid phaseAtomId i yes && phaseExprTargetsValid phaseAtomId i no

def phaseSlotsValidOk {PCount PhaseCount DCount NCount ActCount TauCount : Nat}
    (spec : SlotSpec PCount PhaseCount DCount NCount ActCount TauCount)
    (phaseAtomId : Fin PCount → Fin PhaseCount → Option Nat) : Bool :=
  finAll PCount (fun i => (phaseAtomId i spec.defaultPhase).isSome) &&
  finAll TauCount (fun t =>
    let ta : Fin ActCount := ⟨t.val, Nat.lt_of_lt_of_le t.isLt spec.tauLe⟩
    finAll PCount (fun i =>
      if spec.writesPhase ta i then phaseExprTargetsValid phaseAtomId i (spec.tauPhaseExpr t i) else true))

def allGensEquiv {d VarCount PCount PhaseCount DCount NCount ActCount TauCount : Nat}
    {sizes : Fin d → Nat}
    (spec : SlotSpec PCount PhaseCount DCount NCount ActCount TauCount)
    (gens : List (FinPerm sizes))
    (phaseInfo : Fin PCount → Option (KeyTag sizes))
    (dataInfo : Fin DCount → Option (KeyTag sizes))
    (natInfo : Fin NCount → Option (KeyTag sizes))
    (actInfo : Fin ActCount → Option (KeyTag sizes))
    (varLayout : Fin VarCount → VarLayout sizes PCount DCount NCount)
    (phaseAtomId : Fin PCount → Fin PhaseCount → Option Nat)
    (actFormId : Fin ActCount → Nat)
    (tauGuardId : Fin TauCount → Nat)
    (tauCondId : Fin TauCount → Nat → Nat)
    (tauDataId : Fin TauCount → Fin DCount → Nat)
    (tauNatId : Fin TauCount → Fin NCount → Nat) : Bool :=
  gens.all fun fp =>
    if h : fp.isValid = true then
      permEquivOk spec phaseInfo dataInfo natInfo actInfo varLayout phaseAtomId
        actFormId tauGuardId tauCondId tauDataId tauNatId (fp.toGroupPerm h)
    else false

/- ===========================================================================
   4. Concrete Composed Rule-IR Model (`ConfluenceSymRule.Model`)
   =========================================================================== -/

noncomputable section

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
    (PCount PhaseCount DCount NCount : Nat) :=
  ConfluenceRule.State (Val sizes A) PCount PhaseCount DCount NCount

structure Model (d : Nat) (sizes : Fin d → Nat) (VarCount : Nat) (A : Type) [HasNatAtom A]
    (consts : List (ConstVal sizes))
    (PCount PhaseCount DCount NCount ActCount TauCount : Nat) where
  spec : SlotSpec PCount PhaseCount DCount NCount ActCount TauCount
  ops : AtomOps A
  gens : List (FinPerm sizes)
  phaseInfo : Fin PCount → Option (KeyTag sizes)
  dataInfo : Fin DCount → Option (KeyTag sizes)
  natInfo : Fin NCount → Option (KeyTag sizes)
  actInfo : Fin ActCount → Option (KeyTag sizes)
  varLayout : Fin VarCount → VarLayout sizes PCount DCount NCount
  phaseAtomId : Fin PCount → Fin PhaseCount → Option Nat
  initForm : EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  obsForm : EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  actFormId : Fin ActCount → Nat
  actForms : Nat → EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  tauGuardId : Fin TauCount → Nat
  tauGuardForms : Nat → EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  tauCondId : Fin TauCount → Nat → Nat
  tauCondForms : Nat → EquivRule.Form d (Fin VarCount ⊕ Fin consts.length)
  tauDataId : Fin TauCount → Fin DCount → Nat
  tauDataExprs : Nat → EquivRule.Expr d (Fin VarCount ⊕ Fin consts.length)
  tauNatId : Fin TauCount → Fin NCount → Nat
  tauNatExprs : Nat → EquivRule.Expr d (Fin VarCount ⊕ Fin consts.length)
  gensValid : generatorsValid consts gens = true
  infosUnique :
    (infoUnique phaseInfo && infoUnique dataInfo && infoUnique natInfo && infoUnique actInfo) = true
  slotsSortComplete :
    (infoAllSortKeys phaseInfo && infoAllSortKeys dataInfo && infoAllSortKeys natInfo) = true
  scalarLayoutsUnkeyed :
    finAll VarCount (fun v =>
      match varLayout v with
      | .scalar (.phase i) => (phaseInfo i).isNone
      | .scalar (.data j) => (dataInfo j).isNone
      | .scalar (.nat k) => (natInfo k).isNone
      | .map _ => true) = true
  phaseSlotsValid : phaseSlotsValidOk spec phaseAtomId = true
  gensEquiv :
    allGensEquiv spec gens phaseInfo dataInfo natInfo actInfo varLayout phaseAtomId
      actFormId tauGuardId tauCondId tauDataId tauNatId = true

namespace Model
variable {d : Nat} {sizes : Fin d → Nat} {VarCount : Nat} {A : Type} [HasNatAtom A]
  {consts : List (ConstVal sizes)} {PCount PhaseCount DCount NCount ActCount TauCount : Nat}
  (m : Model d sizes VarCount A consts PCount PhaseCount DCount NCount ActCount TauCount)

def tauAct (t : Fin TauCount) : Fin ActCount :=
  ⟨t.val, Nat.lt_of_lt_of_le t.isLt m.spec.tauLe⟩

def actKeys (a : Fin ActCount) : List (Key sizes) :=
  match m.actInfo a with
  | none => []
  | some tag => tag.2

def phaseValid (s : SlotState sizes A PCount PhaseCount DCount NCount) : Prop :=
  ∀ i : Fin PCount, (m.phaseAtomId i (s.1 i)).isSome = true

def evalSlotRef (s : SlotState sizes A PCount PhaseCount DCount NCount) :
    SlotRef PCount DCount NCount → Val sizes A
  | .phase i =>
    match m.phaseAtomId i (s.1 i) with
    | some aid => Val.atom (m.ops.atomVal aid)
    | none => Val.err
  | .data j => s.2.1 j
  | .nat k => Val.atom (m.ops.intAtom (Int.ofNat (s.2.2 k)))

def embedVar (s : SlotState sizes A PCount PhaseCount DCount NCount) (v : Fin VarCount) : Val sizes A :=
  match m.varLayout v with
  | .scalar sr => m.evalSlotRef s sr
  | .map entries => Val.fn (entries.map fun kv => (kv.1.toVal m.ops, m.evalSlotRef s kv.2))

def embedState (s : SlotState sizes A PCount PhaseCount DCount NCount) :
    EquivRule.State (Fin VarCount ⊕ Fin consts.length) sizes A
  | .inl v => m.embedVar s v
  | .inr c => ConstVal.toVal m.ops consts[c]

def obsClassRep (i : Fin PCount) (cls : Nat) : Fin PhaseCount :=
  ((List.finRange PhaseCount).find? (fun ph => (m.phaseAtomId i ph).isSome && decide (m.spec.obsPhaseClass i ph = cls))).getD m.spec.defaultPhase

def reconstructObsState (pc : Fin PCount → Nat) (dVal : Fin DCount → Val sizes A) (nVal : Fin NCount → Nat) :
    SlotState sizes A PCount PhaseCount DCount NCount :=
  (fun i => m.obsClassRep i (pc i), dVal, nVal)

def toSlotModel :
    SlotModel (Val sizes A) (SlotState sizes A PCount PhaseCount DCount NCount)
      PCount PhaseCount DCount NCount ActCount TauCount where
  toSlotSpec := m.spec
  defaultVal := Val.err
  initial s := m.phaseValid s ∧ evalForm m.ops (m.embedState s) (m.embedState s) emptyEnv m.initForm
  tauGuard t mp md mn :=
    evalForm m.ops (m.embedState (mp, md, mn)) (m.embedState (mp, md, mn))
      (envOfKeys (m.actKeys (m.tauAct t))) (m.tauGuardForms (m.tauGuardId t))
  tauCond t cid mp md mn :=
    evalForm m.ops (m.embedState (mp, md, mn)) (m.embedState (mp, md, mn))
      (envOfKeys (m.actKeys (m.tauAct t))) (m.tauCondForms (m.tauCondId t cid))
  tauData t mp md mn j :=
    evalExpr m.ops (m.embedState (mp, md, mn)) (m.embedState (mp, md, mn))
      (envOfKeys (m.actKeys (m.tauAct t))) (m.tauDataExprs (m.tauDataId t j))
  tauNatOther t mp md mn k :=
    valNat m.ops (evalExpr m.ops (m.embedState (mp, md, mn)) (m.embedState (mp, md, mn))
      (envOfKeys (m.actKeys (m.tauAct t))) (m.tauNatExprs (m.tauNatId t k)))
  actGuard a w mp md mn :=
    m.phaseValid w ∧
    evalForm m.ops (m.embedState (mp, md, mn)) (m.embedState w)
      (envOfKeys (m.actKeys a)) (m.actForms (m.actFormId a))
  actPhase _ w _ _ _ i := w.1 i
  actData _ w _ _ _ j := w.2.1 j
  actNat _ w _ _ _ k := w.2.2 k
  observe pc dVal nVal :=
    let rs := m.reconstructObsState pc dVal nVal
    evalForm m.ops (m.embedState rs) (m.embedState rs) emptyEnv m.obsForm

def renameSlotState (p : GroupPerm sizes) (s : SlotState sizes A PCount PhaseCount DCount NCount) :
    SlotState sizes A PCount PhaseCount DCount NCount :=
  ( fun i => s.1 (permIdx m.phaseInfo p.inverse i),
    fun j => renameVal p (s.2.1 (permIdx m.dataInfo p.inverse j)),
    fun k => s.2.2 (permIdx m.natInfo p.inverse k) )

private theorem phaseInfo_unique : infoUnique m.phaseInfo = true := by
  have h := m.infosUnique; simp only [Bool.and_eq_true] at h; exact h.1.1.1
private theorem dataInfo_unique : infoUnique m.dataInfo = true := by
  have h := m.infosUnique; simp only [Bool.and_eq_true] at h; exact h.1.1.2
private theorem natInfo_unique : infoUnique m.natInfo = true := by
  have h := m.infosUnique; simp only [Bool.and_eq_true] at h; exact h.1.2
private theorem actInfo_unique : infoUnique m.actInfo = true := by
  have h := m.infosUnique; simp only [Bool.and_eq_true] at h; exact h.2
private theorem phaseInfo_sortComplete : infoAllSortKeys m.phaseInfo = true := by
  have h := m.slotsSortComplete; simp only [Bool.and_eq_true] at h; exact h.1.1
private theorem dataInfo_sortComplete : infoAllSortKeys m.dataInfo = true := by
  have h := m.slotsSortComplete; simp only [Bool.and_eq_true] at h; exact h.1.2
private theorem natInfo_sortComplete : infoAllSortKeys m.natInfo = true := by
  have h := m.slotsSortComplete; simp only [Bool.and_eq_true] at h; exact h.2

private theorem phase_cl (p : GroupPerm sizes) : InfoClosedTwoSided m.phaseInfo p :=
  infoAllSortKeys_closedTwoSided m.phaseInfo_sortComplete p
private theorem data_cl (p : GroupPerm sizes) : InfoClosedTwoSided m.dataInfo p :=
  infoAllSortKeys_closedTwoSided m.dataInfo_sortComplete p
private theorem nat_cl (p : GroupPerm sizes) : InfoClosedTwoSided m.natInfo p :=
  infoAllSortKeys_closedTwoSided m.natInfo_sortComplete p

private theorem permSlotRef_identity (sr : SlotRef PCount DCount NCount) :
    permSlotRef m.phaseInfo m.dataInfo m.natInfo GroupPerm.identity sr = sr := by
  cases sr with
  | phase i => exact congrArg SlotRef.phase (permIdx_identity m.phaseInfo_unique i)
  | data j => exact congrArg SlotRef.data (permIdx_identity m.dataInfo_unique j)
  | nat k => exact congrArg SlotRef.nat (permIdx_identity m.natInfo_unique k)

private theorem permSlotRef_then (p q : GroupPerm sizes) (sr : SlotRef PCount DCount NCount) :
    permSlotRef m.phaseInfo m.dataInfo m.natInfo (p.then q) sr =
      permSlotRef m.phaseInfo m.dataInfo m.natInfo q (permSlotRef m.phaseInfo m.dataInfo m.natInfo p sr) := by
  cases sr with
  | phase i => exact congrArg SlotRef.phase (permIdx_then m.phaseInfo_unique (m.phase_cl p).1 (m.phase_cl q).1 i)
  | data j => exact congrArg SlotRef.data (permIdx_then m.dataInfo_unique (m.data_cl p).1 (m.data_cl q).1 j)
  | nat k => exact congrArg SlotRef.nat (permIdx_then m.natInfo_unique (m.nat_cl p).1 (m.nat_cl q).1 k)

private theorem permSlotRef_inverse_right (p : GroupPerm sizes) (sr : SlotRef PCount DCount NCount) :
    permSlotRef m.phaseInfo m.dataInfo m.natInfo p
      (permSlotRef m.phaseInfo m.dataInfo m.natInfo p.inverse sr) = sr := by
  cases sr with
  | phase i => exact congrArg SlotRef.phase (permIdx_inverse_right m.phaseInfo_unique (m.phase_cl p) i)
  | data j => exact congrArg SlotRef.data (permIdx_inverse_right m.dataInfo_unique (m.data_cl p) j)
  | nat k => exact congrArg SlotRef.nat (permIdx_inverse_right m.natInfo_unique (m.nat_cl p) k)

/-- Semantic equivariance invariant propagated across `GeneratedMem m.gens`. -/
structure PermEquiv (p : GroupPerm sizes) : Prop where
  actClosed : InfoClosedTwoSided m.actInfo p
  layoutFwd : ∀ v, VarLayoutClosed m.phaseInfo m.dataInfo m.natInfo (m.varLayout v) p
  layoutBwd : ∀ v, VarLayoutClosed m.phaseInfo m.dataInfo m.natInfo (m.varLayout v) p.inverse
  phaseAtomId_eq : ∀ i ph, m.phaseAtomId (permIdx m.phaseInfo p i) ph = m.phaseAtomId i ph
  phaseRank_eq : ∀ i ph, m.spec.phaseRank (permIdx m.phaseInfo p i) ph = m.spec.phaseRank i ph
  obsPhaseClass_eq : ∀ i ph, m.spec.obsPhaseClass (permIdx m.phaseInfo p i) ph = m.spec.obsPhaseClass i ph
  obsData_eq : ∀ j, m.spec.obsData (permIdx m.dataInfo p j) = m.spec.obsData j
  natMeasureKind_eq : ∀ k, m.spec.natMeasureKind (permIdx m.natInfo p k) = m.spec.natMeasureKind k
  obsNat_eq : ∀ k, m.spec.obsNat (permIdx m.natInfo p k) = m.spec.obsNat k
  tauClosed : ∀ a, (permIdx m.actInfo p a).val < TauCount ↔ a.val < TauCount
  actFormId_eq : ∀ a, m.actFormId (permIdx m.actInfo p a) = m.actFormId a
  readsPhase_eq : ∀ a i, m.spec.readsPhase (permIdx m.actInfo p a) (permIdx m.phaseInfo p i) = m.spec.readsPhase a i
  writesPhase_eq : ∀ a i, m.spec.writesPhase (permIdx m.actInfo p a) (permIdx m.phaseInfo p i) = m.spec.writesPhase a i
  guardPhase_eq : ∀ a i, m.spec.guardPhase (permIdx m.actInfo p a) (permIdx m.phaseInfo p i) = m.spec.guardPhase a i
  readsData_eq : ∀ a j, m.spec.readsData (permIdx m.actInfo p a) (permIdx m.dataInfo p j) = m.spec.readsData a j
  writesData_eq : ∀ a j, m.spec.writesData (permIdx m.actInfo p a) (permIdx m.dataInfo p j) = m.spec.writesData a j
  readsNat_eq : ∀ a k, m.spec.readsNat (permIdx m.actInfo p a) (permIdx m.natInfo p k) = m.spec.readsNat a k
  writesNat_eq : ∀ a k, m.spec.writesNat (permIdx m.actInfo p a) (permIdx m.natInfo p k) = m.spec.writesNat a k
  tauGuardId_eq : ∀ (t : Fin TauCount) (h : (permIdx m.actInfo p (m.tauAct t)).val < TauCount),
    m.tauGuardId ⟨(permIdx m.actInfo p (m.tauAct t)).val, h⟩ = m.tauGuardId t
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
    (h : permEquivOk m.spec m.phaseInfo m.dataInfo m.natInfo m.actInfo m.varLayout m.phaseAtomId
      m.actFormId m.tauGuardId m.tauCondId m.tauDataId m.tauNatId p = true) :
    m.PermEquiv p := by
  unfold permEquivOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hAF, hAB⟩, hLay⟩, ⟨⟨hSlP, hSlD⟩, hSlN⟩⟩, hAct⟩, hTau⟩ := h
  refine {
    actClosed := ⟨infoClosedByPerm_sound hAF, infoClosedByPerm_sound hAB⟩
    layoutFwd := fun v => varLayoutClosedByPerm_sound (Bool.and_eq_true _ _ |>.mp (finAll_eq_true hLay v)).1
    layoutBwd := fun v => varLayoutClosedByPerm_sound (Bool.and_eq_true _ _ |>.mp (finAll_eq_true hLay v)).2
    phaseAtomId_eq := fun i ph => by
      have hi := finAll_eq_true (finAll_eq_true hSlP i) ph
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1.1
    phaseRank_eq := fun i ph => by
      have hi := finAll_eq_true (finAll_eq_true hSlP i) ph
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1.2
    obsPhaseClass_eq := fun i ph => by
      have hi := finAll_eq_true (finAll_eq_true hSlP i) ph
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.2
    obsData_eq := fun j => decide_eq_true_eq.mp (finAll_eq_true hSlD j)
    natMeasureKind_eq := fun k => by
      have hk := finAll_eq_true hSlN k; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1
    obsNat_eq := fun k => by
      have hk := finAll_eq_true hSlN k; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.2
    tauClosed := fun a => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ⟨fun hlt => of_decide_eq_true (ha.1.1.1.1.symm.trans (decide_eq_true hlt)),
             fun hlt => of_decide_eq_true (ha.1.1.1.1.trans (decide_eq_true hlt))⟩
    actFormId_eq := fun a => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1.1.1.2
    readsPhase_eq := fun a i => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hi := finAll_eq_true ha.1.1.2 i; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1.1
    writesPhase_eq := fun a i => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hi := finAll_eq_true ha.1.1.2 i; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1.2
    guardPhase_eq := fun a i => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hi := finAll_eq_true ha.1.1.2 i; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.2
    readsData_eq := fun a j => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hj := finAll_eq_true ha.1.2 j; simp only [Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.1
    writesData_eq := fun a j => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hj := finAll_eq_true ha.1.2 j; simp only [Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.2
    readsNat_eq := fun a k => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hk := finAll_eq_true ha.2 k; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1
    writesNat_eq := fun a k => by
      have ha := finAll_eq_true hAct a; simp only [Bool.and_eq_true] at ha
      have hk := finAll_eq_true ha.2 k; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.2
    tauGuardId_eq := fun t hlt => by
      have ht := finAll_eq_true hTau t; simp only [tauAct] at hlt
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at ht; exact ht.1.1.1
    tauPhaseExpr_eq := fun t hlt i => by
      have ht := finAll_eq_true hTau t; simp only [tauAct] at hlt
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at ht
      have hi := finAll_eq_true ht.1.1.2 i; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1
    tauCondId_eq := fun t hlt i => by
      have ht := finAll_eq_true hTau t; simp only [tauAct] at hlt
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at ht
      have hi := finAll_eq_true ht.1.1.2 i; simp only [Bool.and_eq_true] at hi; exact hi.2
    tauDataId_eq := fun t hlt j hw => by
      have ht := finAll_eq_true hTau t; simp only [tauAct] at hlt hw
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at ht
      have hj := finAll_eq_true ht.1.2 j; simp only [hw, ite_true, decide_eq_true_eq] at hj; exact hj
    tauNatOp_eq := fun t hlt k => by
      have ht := finAll_eq_true hTau t; simp only [tauAct] at hlt
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at ht
      have hk := finAll_eq_true ht.2 k; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1
    tauNatId_eq := fun t hlt k hw hop => by
      have ht := finAll_eq_true hTau t; simp only [tauAct] at hlt hw
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at ht
      have hk := finAll_eq_true ht.2 k
      simp only [Bool.and_eq_true, hw, ite_true, hop, decide_eq_true_eq] at hk; exact hk.2
  }

private theorem varLayoutClosed_identity (v : Fin VarCount) :
    VarLayoutClosed m.phaseInfo m.dataInfo m.natInfo (m.varLayout v) GroupPerm.identity := by
  have hv := finAll_eq_true m.scalarLayoutsUnkeyed v
  cases h : m.varLayout v with
  | scalar sr => rw [h] at hv; cases sr <;> exact Option.isNone_iff_eq_none.mp hv
  | map entries =>
    intro entry hent; rw [MapKey.rename_identity, m.permSlotRef_identity]; exact hent

private theorem tau_id_fin (t : Fin TauCount)
    (hlt : (permIdx m.actInfo GroupPerm.identity (m.tauAct t)).val < TauCount) :
    (⟨(permIdx m.actInfo GroupPerm.identity (m.tauAct t)).val, hlt⟩ : Fin TauCount) = t := by
  apply Fin.ext; simp [permIdx_identity m.actInfo_unique, tauAct]

private theorem allCondIds_true (e : PhaseExpr PhaseCount) :
    e.allCondIds (fun _ => true) = true := by
  induction e with
  | const _ => rfl
  | ite _ _ _ ihy ihn => simp [PhaseExpr.allCondIds, ihy, ihn]

private theorem permEquiv_identity : m.PermEquiv GroupPerm.identity where
  actClosed := infoClosedTwoSided_identity m.actInfo
  layoutFwd := m.varLayoutClosed_identity
  layoutBwd := m.varLayoutClosed_identity
  phaseAtomId_eq := fun _ _ => by rw [permIdx_identity m.phaseInfo_unique]
  phaseRank_eq := fun _ _ => by rw [permIdx_identity m.phaseInfo_unique]
  obsPhaseClass_eq := fun _ _ => by rw [permIdx_identity m.phaseInfo_unique]
  obsData_eq := fun _ => by rw [permIdx_identity m.dataInfo_unique]
  natMeasureKind_eq := fun _ => by rw [permIdx_identity m.natInfo_unique]
  obsNat_eq := fun _ => by rw [permIdx_identity m.natInfo_unique]
  tauClosed := fun _ => by rw [permIdx_identity m.actInfo_unique]
  actFormId_eq := fun _ => by rw [permIdx_identity m.actInfo_unique]
  readsPhase_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.phaseInfo_unique]
  writesPhase_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.phaseInfo_unique]
  guardPhase_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.phaseInfo_unique]
  readsData_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.dataInfo_unique]
  writesData_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.dataInfo_unique]
  readsNat_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.natInfo_unique]
  writesNat_eq := fun _ _ => by rw [permIdx_identity m.actInfo_unique, permIdx_identity m.natInfo_unique]
  tauGuardId_eq := fun t hlt => by rw [m.tau_id_fin t hlt]
  tauPhaseExpr_eq := fun t hlt _ => by rw [m.tau_id_fin t hlt, permIdx_identity m.phaseInfo_unique]
  tauCondId_eq := fun t hlt i => by
    rw [m.tau_id_fin t hlt]; simp only [decide_true]; exact allCondIds_true _
  tauDataId_eq := fun t hlt _ _ => by rw [m.tau_id_fin t hlt, permIdx_identity m.dataInfo_unique]
  tauNatOp_eq := fun t hlt _ => by rw [m.tau_id_fin t hlt, permIdx_identity m.natInfo_unique]
  tauNatId_eq := fun t hlt _ _ _ => by rw [m.tau_id_fin t hlt, permIdx_identity m.natInfo_unique]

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
  layoutFwd := fun v => by
    have h1 := hp.layoutFwd v; have h2 := hq.layoutFwd v
    cases hv : m.varLayout v with
    | scalar sr => rw [hv] at h1; cases sr <;> exact h1
    | map entries =>
      rw [hv] at h1 h2; intro entry hent
      rw [MapKey.rename_then, m.permSlotRef_then p q]; exact h2 _ (h1 entry hent)
  layoutBwd := fun v => by
    have h1 := hp.layoutBwd v; have h2 := hq.layoutBwd v
    cases hv : m.varLayout v with
    | scalar sr => rw [hv] at h1; cases sr <;> exact h1
    | map entries =>
      rw [hv] at h1 h2; intro entry hent
      have hinv : (p.then q).inverse = q.inverse.then p.inverse := GroupPerm.ext fun _ _ => rfl
      rw [hinv, MapKey.rename_then, m.permSlotRef_then q.inverse p.inverse]; exact h1 _ (h2 entry hent)
  phaseAtomId_eq := fun i ph => eq1_then m.phaseInfo_unique (m.phase_cl p).1 (m.phase_cl q).1
    (f := fun x => m.phaseAtomId x ph) (fun x => hp.phaseAtomId_eq x ph) (fun x => hq.phaseAtomId_eq x ph) i
  phaseRank_eq := fun i ph => eq1_then m.phaseInfo_unique (m.phase_cl p).1 (m.phase_cl q).1
    (f := fun x => m.spec.phaseRank x ph) (fun x => hp.phaseRank_eq x ph) (fun x => hq.phaseRank_eq x ph) i
  obsPhaseClass_eq := fun i ph => eq1_then m.phaseInfo_unique (m.phase_cl p).1 (m.phase_cl q).1
    (f := fun x => m.spec.obsPhaseClass x ph) (fun x => hp.obsPhaseClass_eq x ph) (fun x => hq.obsPhaseClass_eq x ph) i
  obsData_eq := eq1_then m.dataInfo_unique (m.data_cl p).1 (m.data_cl q).1 hp.obsData_eq hq.obsData_eq
  natMeasureKind_eq := eq1_then m.natInfo_unique (m.nat_cl p).1 (m.nat_cl q).1 hp.natMeasureKind_eq hq.natMeasureKind_eq
  obsNat_eq := eq1_then m.natInfo_unique (m.nat_cl p).1 (m.nat_cl q).1 hp.obsNat_eq hq.obsNat_eq
  tauClosed := fun a => by
    rw [permIdx_then m.actInfo_unique hp.actClosed.1 hq.actClosed.1]; exact (hq.tauClosed _).trans (hp.tauClosed a)
  actFormId_eq := eq1_then m.actInfo_unique hp.actClosed.1 hq.actClosed.1 hp.actFormId_eq hq.actFormId_eq
  readsPhase_eq := eq2_then m.actInfo_unique m.phaseInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.phase_cl p).1 (m.phase_cl q).1 hp.readsPhase_eq hq.readsPhase_eq
  writesPhase_eq := eq2_then m.actInfo_unique m.phaseInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.phase_cl p).1 (m.phase_cl q).1 hp.writesPhase_eq hq.writesPhase_eq
  guardPhase_eq := eq2_then m.actInfo_unique m.phaseInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.phase_cl p).1 (m.phase_cl q).1 hp.guardPhase_eq hq.guardPhase_eq
  readsData_eq := eq2_then m.actInfo_unique m.dataInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.data_cl p).1 (m.data_cl q).1 hp.readsData_eq hq.readsData_eq
  writesData_eq := eq2_then m.actInfo_unique m.dataInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.data_cl p).1 (m.data_cl q).1 hp.writesData_eq hq.writesData_eq
  readsNat_eq := eq2_then m.actInfo_unique m.natInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.nat_cl p).1 (m.nat_cl q).1 hp.readsNat_eq hq.readsNat_eq
  writesNat_eq := eq2_then m.actInfo_unique m.natInfo_unique hp.actClosed.1 hq.actClosed.1
    (m.nat_cl p).1 (m.nat_cl q).1 hp.writesNat_eq hq.writesNat_eq
  tauGuardId_eq := fun t hlt => by
    rw [m.tau_then_fin hp hq t hlt, hq.tauGuardId_eq, hp.tauGuardId_eq]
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
  layoutFwd := hp.layoutBwd
  layoutBwd := fun v => by
    have hinv : p.inverse.inverse = p := GroupPerm.ext fun _ _ => rfl
    rw [hinv]; exact hp.layoutFwd v
  phaseAtomId_eq := fun i ph => eq1_inv m.phaseInfo_unique (m.phase_cl p)
    (f := fun x => m.phaseAtomId x ph) (fun x => hp.phaseAtomId_eq x ph) i
  phaseRank_eq := fun i ph => eq1_inv m.phaseInfo_unique (m.phase_cl p)
    (f := fun x => m.spec.phaseRank x ph) (fun x => hp.phaseRank_eq x ph) i
  obsPhaseClass_eq := fun i ph => eq1_inv m.phaseInfo_unique (m.phase_cl p)
    (f := fun x => m.spec.obsPhaseClass x ph) (fun x => hp.obsPhaseClass_eq x ph) i
  obsData_eq := eq1_inv m.dataInfo_unique (m.data_cl p) hp.obsData_eq
  natMeasureKind_eq := eq1_inv m.natInfo_unique (m.nat_cl p) hp.natMeasureKind_eq
  obsNat_eq := eq1_inv m.natInfo_unique (m.nat_cl p) hp.obsNat_eq
  tauClosed := fun a => by
    have h := hp.tauClosed (permIdx m.actInfo p.inverse a)
    rw [permIdx_inverse_right m.actInfo_unique hp.actClosed] at h; exact h.symm
  actFormId_eq := eq1_inv m.actInfo_unique hp.actClosed hp.actFormId_eq
  readsPhase_eq := eq2_inv m.actInfo_unique m.phaseInfo_unique hp.actClosed (m.phase_cl p) hp.readsPhase_eq
  writesPhase_eq := eq2_inv m.actInfo_unique m.phaseInfo_unique hp.actClosed (m.phase_cl p) hp.writesPhase_eq
  guardPhase_eq := eq2_inv m.actInfo_unique m.phaseInfo_unique hp.actClosed (m.phase_cl p) hp.guardPhase_eq
  readsData_eq := eq2_inv m.actInfo_unique m.dataInfo_unique hp.actClosed (m.data_cl p) hp.readsData_eq
  writesData_eq := eq2_inv m.actInfo_unique m.dataInfo_unique hp.actClosed (m.data_cl p) hp.writesData_eq
  readsNat_eq := eq2_inv m.actInfo_unique m.natInfo_unique hp.actClosed (m.nat_cl p) hp.readsNat_eq
  writesNat_eq := eq2_inv m.actInfo_unique m.natInfo_unique hp.actClosed (m.nat_cl p) hp.writesNat_eq
  tauGuardId_eq := fun t hlt => by
    have hb := m.tau_inv_back hp t hlt
    have hlt2 : (permIdx m.actInfo p (m.tauAct ⟨_, hlt⟩)).val < TauCount := by rw [hb]; exact t.isLt
    have h := hp.tauGuardId_eq ⟨_, hlt⟩ hlt2
    rw [m.tau_inv_fin hp t hlt hlt2] at h; exact h.symm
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
   5. State, Embedding, Mask, Measure, and Transition Equivariance
   =========================================================================== -/

private theorem renameSlotState_identity (s : SlotState sizes A PCount PhaseCount DCount NCount) :
    m.renameSlotState GroupPerm.identity s = s := by
  have hid : (GroupPerm.identity : GroupPerm sizes).inverse = GroupPerm.identity := GroupPerm.ext fun _ _ => rfl
  apply Prod.ext
  · funext i; simp only [renameSlotState]; rw [hid, permIdx_identity m.phaseInfo_unique]
  · apply Prod.ext
    · funext j; simp only [renameSlotState]; rw [hid, permIdx_identity m.dataInfo_unique, renameVal_identity]
    · funext k; simp only [renameSlotState]; rw [hid, permIdx_identity m.natInfo_unique]

private theorem renameSlotState_then (p q : GroupPerm sizes)
    (s : SlotState sizes A PCount PhaseCount DCount NCount) :
    m.renameSlotState (p.then q) s = m.renameSlotState q (m.renameSlotState p s) := by
  have hinv : (p.then q).inverse = q.inverse.then p.inverse := GroupPerm.ext fun _ _ => rfl
  apply Prod.ext
  · funext i
    simp only [renameSlotState]
    rw [hinv, permIdx_then m.phaseInfo_unique (m.phase_cl q).2 (m.phase_cl p).2]
  · apply Prod.ext
    · funext j
      simp only [renameSlotState]
      rw [hinv, permIdx_then m.dataInfo_unique (m.data_cl q).2 (m.data_cl p).2, renameVal_then]
    · funext k
      simp only [renameSlotState]
      rw [hinv, permIdx_then m.natInfo_unique (m.nat_cl q).2 (m.nat_cl p).2]

private theorem renameSlotState_inverse (p : GroupPerm sizes)
    (s : SlotState sizes A PCount PhaseCount DCount NCount) :
    m.renameSlotState p.inverse (m.renameSlotState p s) = s := by
  have hinv : p.inverse.inverse = p := GroupPerm.ext fun _ _ => rfl
  apply Prod.ext
  · funext i
    simp only [renameSlotState]; rw [hinv, permIdx_inverse m.phaseInfo_unique (m.phase_cl p)]
  · apply Prod.ext
    · funext j
      simp only [renameSlotState]; rw [hinv, permIdx_inverse m.dataInfo_unique (m.data_cl p), renameVal_inverse]
    · funext k
      simp only [renameSlotState]; rw [hinv, permIdx_inverse m.natInfo_unique (m.nat_cl p)]

private theorem phaseValid_rename {p : GroupPerm sizes} (hp : m.PermEquiv p)
    (s : SlotState sizes A PCount PhaseCount DCount NCount) :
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
    (s : SlotState sizes A PCount PhaseCount DCount NCount) (sr : SlotRef PCount DCount NCount) :
    m.evalSlotRef (m.renameSlotState p s) (permSlotRef m.phaseInfo m.dataInfo m.natInfo p sr) =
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

private theorem embedState_rename {p : GroupPerm sizes} (hmem : GeneratedMem m.gens p)
    (hp : m.PermEquiv p) (s : SlotState sizes A PCount PhaseCount DCount NCount) :
    m.embedState (m.renameSlotState p s) = renameState p (m.embedState s) := by
  have hfix : fixesConsts consts p = true := generatedMem_fixesConsts m.gensValid hmem
  funext x
  cases x with
  | inr c =>
    simp only [embedState, renameState]
    exact (fixesConsts_toVal m.ops hfix (List.getElem_mem c.isLt)).symm
  | inl v =>
    simp only [embedState, renameState, embedVar]
    have hfwd := hp.layoutFwd v; have hbwd := hp.layoutBwd v
    cases hv : m.varLayout v with
    | scalar sr =>
      rw [hv] at hfwd
      have hfixSr : permSlotRef m.phaseInfo m.dataInfo m.natInfo p sr = sr := by
        cases sr with
        | phase i => simp [VarLayoutClosed] at hfwd; simp [permSlotRef, permIdx, hfwd]
        | data j => simp [VarLayoutClosed] at hfwd; simp [permSlotRef, permIdx, hfwd]
        | nat k => simp [VarLayoutClosed] at hfwd; simp [permSlotRef, permIdx, hfwd]
      have h := m.evalSlotRef_rename hp s sr; rwa [hfixSr] at h
    | map entries =>
      rw [hv] at hfwd hbwd
      rw [Val.rename_fn, List.map_map, Val.fn_eq_iff]
      intro kv; simp only [List.mem_map, Function.comp_apply]
      constructor
      · rintro ⟨⟨mk', sr'⟩, hent', rfl⟩
        let mk := mk'.rename p.inverse
        let sr := permSlotRef m.phaseInfo m.dataInfo m.natInfo p.inverse sr'
        refine ⟨(mk, sr), hbwd (mk', sr') hent', Prod.ext ?_ ?_⟩
        · rw [← MapKey.toVal_rename, MapKey.rename_right]
        · rw [← m.evalSlotRef_rename hp s sr, m.permSlotRef_inverse_right p]
      · rintro ⟨⟨mk, sr⟩, hent, rfl⟩
        exact ⟨(mk.rename p, permSlotRef m.phaseInfo m.dataInfo m.natInfo p sr),
          hfwd (mk, sr) hent, Prod.ext (MapKey.toVal_rename m.ops p mk) (m.evalSlotRef_rename hp s sr)⟩

private theorem actKeys_rename {p : GroupPerm sizes} (hp : m.PermEquiv p) (a : Fin ActCount) :
    m.actKeys (permIdx m.actInfo p a) = (m.actKeys a).map p.toFun := by
  unfold actKeys
  rw [info_permIdx m.actInfo_unique hp.actClosed.1 a]
  cases m.actInfo a <;> rfl

private theorem maskState_rename {p : GroupPerm sizes} (hp : m.PermEquiv p)
    (a : Fin ActCount) (s : SlotState sizes A PCount PhaseCount DCount NCount) :
    let a' := permIdx m.actInfo p a
    (m.toSlotModel.maskPhase (m.spec.readsPhase a') (m.renameSlotState p s).1,
     m.toSlotModel.maskData (m.spec.readsData a') (m.renameSlotState p s).2.1,
     maskNat (m.spec.readsNat a') (m.renameSlotState p s).2.2) =
    m.renameSlotState p
      (m.toSlotModel.maskPhase (m.spec.readsPhase a) s.1,
       m.toSlotModel.maskData (m.spec.readsData a) s.2.1,
       maskNat (m.spec.readsNat a) s.2.2) := by
  apply Prod.ext
  · funext i
    simp only [SlotModel.maskPhase, renameSlotState]
    have hr : m.spec.readsPhase (permIdx m.actInfo p a) i =
        m.spec.readsPhase a (permIdx m.phaseInfo p.inverse i) := by
      have h := hp.readsPhase_eq a (permIdx m.phaseInfo p.inverse i)
      rwa [permIdx_inverse_right m.phaseInfo_unique (m.phase_cl p)] at h
    rw [hr]
  · apply Prod.ext
    · funext j
      simp only [SlotModel.maskData, renameSlotState]
      have hr : m.spec.readsData (permIdx m.actInfo p a) j =
          m.spec.readsData a (permIdx m.dataInfo p.inverse j) := by
        have h := hp.readsData_eq a (permIdx m.dataInfo p.inverse j)
        rwa [permIdx_inverse_right m.dataInfo_unique (m.data_cl p)] at h
      rw [hr]; split
      · rfl
      · exact (Val.rename_err (A := A) p).symm
    · funext k
      simp only [maskNat, renameSlotState]
      have hr : m.spec.readsNat (permIdx m.actInfo p a) k =
          m.spec.readsNat a (permIdx m.natInfo p.inverse k) := by
        have h := hp.readsNat_eq a (permIdx m.natInfo p.inverse k)
        rwa [permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h
      rw [hr]

private theorem measure_rename {p : GroupPerm sizes} (hp : m.PermEquiv p)
    (s : SlotState sizes A PCount PhaseCount DCount NCount) :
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
  have hN : foldlAdd (fun k => (m.spec.natMeasureKind k).eval ((m.renameSlotState p s).2.2 k)) (List.finRange NCount) =
      foldlAdd (fun k => (m.spec.natMeasureKind k).eval (s.2.2 k)) (List.finRange NCount) := by
    have hcongr : (fun k => (m.spec.natMeasureKind k).eval (s.2.2 (permIdx m.natInfo p.inverse k))) =
        (fun k => (m.spec.natMeasureKind (permIdx m.natInfo p.inverse k)).eval (s.2.2 (permIdx m.natInfo p.inverse k))) := by
      funext k; rw [hpInv.natMeasureKind_eq k]
    change foldlAdd (fun k => (m.spec.natMeasureKind k).eval (s.2.2 (permIdx m.natInfo p.inverse k))) (List.finRange NCount) = _
    rw [hcongr]
    exact foldlAdd_bijection (fun k => (m.spec.natMeasureKind k).eval (s.2.2 k))
      (permIdx m.natInfo p.inverse) (permIdx m.natInfo p)
      (permIdx_inverse_right m.natInfo_unique (m.nat_cl p))
      (permIdx_inverse m.natInfo_unique (m.nat_cl p))
  change foldlAdd (fun i => m.spec.phaseRank i ((m.renameSlotState p s).1 i)) (List.finRange PCount) +
    foldlAdd (fun k => (m.spec.natMeasureKind k).eval ((m.renameSlotState p s).2.2 k)) (List.finRange NCount) =
    foldlAdd (fun i => m.spec.phaseRank i (s.1 i)) (List.finRange PCount) +
    foldlAdd (fun k => (m.spec.natMeasureKind k).eval (s.2.2 k)) (List.finRange NCount)
  rw [hP, hN]

private theorem tauStep_rename {p : GroupPerm sizes} (hmem : GeneratedMem m.gens p)
    (hp : m.PermEquiv p) (t : Fin TauCount)
    (hlt : (permIdx m.actInfo p (m.tauAct t)).val < TauCount)
    (s u : SlotState sizes A PCount PhaseCount DCount NCount)
    (ht : m.toSlotModel.tauStep t s u) :
    m.toSlotModel.tauStep ⟨(permIdx m.actInfo p (m.tauAct t)).val, hlt⟩
      (m.renameSlotState p s) (m.renameSlotState p u) := by
  let t' : Fin TauCount := ⟨(permIdx m.actInfo p (m.tauAct t)).val, hlt⟩
  have hta' : m.toSlotModel.tauAct t' = permIdx m.actInfo p (m.tauAct t) := Fin.ext rfl
  obtain ⟨⟨hpg, hng, htg⟩, rfl⟩ := ht
  have hmask := m.maskState_rename hp (m.tauAct t) s
  have hemb := m.embedState_rename hmem hp
    (m.toSlotModel.maskPhase (m.spec.readsPhase (m.tauAct t)) s.1,
     m.toSlotModel.maskData (m.spec.readsData (m.tauAct t)) s.2.1,
     maskNat (m.spec.readsNat (m.tauAct t)) s.2.2)
  have hkeys : envOfKeys (A := A) (m.actKeys (m.tauAct t')) = renameEnv p (envOfKeys (A := A) (m.actKeys (m.tauAct t))) := by
    have : m.tauAct t' = permIdx m.actInfo p (m.tauAct t) := Fin.ext rfl
    rw [this, m.actKeys_rename hp, renameEnv_envOfKeys]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i ph hgp
    simp only [renameSlotState]
    have hgp0 : m.spec.guardPhase (m.tauAct t) (permIdx m.phaseInfo p.inverse i) = some ph := by
      have h := hp.guardPhase_eq (m.tauAct t) (permIdx m.phaseInfo p.inverse i)
      rw [permIdx_inverse_right m.phaseInfo_unique (m.phase_cl p)] at h
      change m.spec.guardPhase (m.toSlotModel.tauAct t') i = some ph at hgp
      rw [hta'] at hgp
      exact h.symm.trans hgp
    exact hpg (permIdx m.phaseInfo p.inverse i) ph hgp0
  · intro k
    have hngk := hng (permIdx m.natInfo p.inverse k)
    have hmk : m.spec.natMeasureKind k = m.spec.natMeasureKind (permIdx m.natInfo p.inverse k) := by
      have h := hp.natMeasureKind_eq (permIdx m.natInfo p.inverse k)
      rwa [permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h
    have hop : m.spec.tauNatOp t' k = m.spec.tauNatOp t (permIdx m.natInfo p.inverse k) := by
      have h := hp.tauNatOp_eq t hlt (permIdx m.natInfo p.inverse k)
      rwa [permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h
    change match m.spec.natMeasureKind k, m.spec.tauNatOp t' k with
      | .direct, .dec d => d ≤ (m.renameSlotState p s).2.2 k
      | .toBound b, .inc d => (m.renameSlotState p s).2.2 k + d ≤ b
      | _, _ => True
    rw [hmk, hop]; exact hngk
  · change evalForm m.ops
      (m.embedState (m.toSlotModel.maskPhase (m.spec.readsPhase (m.toSlotModel.tauAct t')) (m.renameSlotState p s).1,
                     m.toSlotModel.maskData (m.spec.readsData (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.1,
                     maskNat (m.spec.readsNat (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.2))
      (m.embedState (m.toSlotModel.maskPhase (m.spec.readsPhase (m.toSlotModel.tauAct t')) (m.renameSlotState p s).1,
                     m.toSlotModel.maskData (m.spec.readsData (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.1,
                     maskNat (m.spec.readsNat (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.2))
      (envOfKeys (m.actKeys (m.tauAct t'))) (m.tauGuardForms (m.tauGuardId t'))
    rw [hta', hmask, hemb, hkeys, hp.tauGuardId_eq t hlt]
    exact (evalForm_equivariant p m.ops _ _ _ _).mpr htg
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
            (m.embedState (m.toSlotModel.maskPhase (m.spec.readsPhase (m.toSlotModel.tauAct t')) (m.renameSlotState p s).1,
                           m.toSlotModel.maskData (m.spec.readsData (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.1,
                           maskNat (m.spec.readsNat (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.2))
            (m.embedState (m.toSlotModel.maskPhase (m.spec.readsPhase (m.toSlotModel.tauAct t')) (m.renameSlotState p s).1,
                           m.toSlotModel.maskData (m.spec.readsData (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.1,
                           maskNat (m.spec.readsNat (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.2))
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
              (m.embedState (m.toSlotModel.maskPhase (m.spec.readsPhase (m.toSlotModel.tauAct t')) (m.renameSlotState p s).1,
                             m.toSlotModel.maskData (m.spec.readsData (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.1,
                             maskNat (m.spec.readsNat (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.2))
              (m.embedState (m.toSlotModel.maskPhase (m.spec.readsPhase (m.toSlotModel.tauAct t')) (m.renameSlotState p s).1,
                             m.toSlotModel.maskData (m.spec.readsData (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.1,
                             maskNat (m.spec.readsNat (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.2))
              (envOfKeys (m.actKeys (m.tauAct t'))) (m.tauDataExprs (m.tauDataId t' j))
          rw [hta', hmask, hemb, hkeys, hdid]
          exact (evalExpr_equivariant p m.ops _ _ _ _).symm
        · simp [hwt]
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
        change (if m.spec.writesNat (m.tauAct t) k0 = true then _ else s.2.2 k0) =
          (if m.spec.writesNat (m.toSlotModel.tauAct t') k = true then _ else s.2.2 k0)
        rw [hw]
        by_cases hwt : m.spec.writesNat (m.tauAct t) k0 = true
        · simp only [hwt, ite_true]
          change (match m.spec.tauNatOp t k0 with
            | .keep => s.2.2 k0
            | .dec d => maskNat (m.spec.readsNat (m.tauAct t)) s.2.2 k0 - d
            | .inc d => maskNat (m.spec.readsNat (m.tauAct t)) s.2.2 k0 + d
            | .other => m.toSlotModel.tauNatOther t
                (m.toSlotModel.maskPhase (m.spec.readsPhase (m.tauAct t)) s.1)
                (m.toSlotModel.maskData (m.spec.readsData (m.tauAct t)) s.2.1)
                (maskNat (m.spec.readsNat (m.tauAct t)) s.2.2) k0) =
            (match m.spec.tauNatOp t' k with
            | .keep => s.2.2 k0
            | .dec d => maskNat (m.spec.readsNat (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.2 k - d
            | .inc d => maskNat (m.spec.readsNat (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.2 k + d
            | .other => m.toSlotModel.tauNatOther t'
                (m.toSlotModel.maskPhase (m.spec.readsPhase (m.toSlotModel.tauAct t')) (m.renameSlotState p s).1)
                (m.toSlotModel.maskData (m.spec.readsData (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.1)
                (maskNat (m.spec.readsNat (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.2) k)
          rw [hop]
          cases hopk : m.spec.tauNatOp t k0 with
          | keep => rfl
          | dec d => simp [maskNat, renameSlotState, hr, k0]
          | inc d => simp [maskNat, renameSlotState, hr, k0]
          | other =>
            have hnid : m.tauNatId t' k = m.tauNatId t k0 := by
              have h := hp.tauNatId_eq t hlt k0 hwt hopk
              rwa [permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h
            change valNat m.ops (evalExpr m.ops _ _ (envOfKeys (m.actKeys (m.tauAct t))) (m.tauNatExprs (m.tauNatId t k0))) =
              valNat m.ops (evalExpr m.ops
                (m.embedState (m.toSlotModel.maskPhase (m.spec.readsPhase (m.toSlotModel.tauAct t')) (m.renameSlotState p s).1,
                               m.toSlotModel.maskData (m.spec.readsData (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.1,
                               maskNat (m.spec.readsNat (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.2))
                (m.embedState (m.toSlotModel.maskPhase (m.spec.readsPhase (m.toSlotModel.tauAct t')) (m.renameSlotState p s).1,
                               m.toSlotModel.maskData (m.spec.readsData (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.1,
                               maskNat (m.spec.readsNat (m.toSlotModel.tauAct t')) (m.renameSlotState p s).2.2))
                (envOfKeys (m.actKeys (m.tauAct t'))) (m.tauNatExprs (m.tauNatId t' k)))
            rw [hta', hmask, hemb, hkeys, hnid, evalExpr_equivariant, valNat_rename]
        · simp [hwt]

private theorem nonTauStep_rename {p : GroupPerm sizes} (hmem : GeneratedMem m.gens p)
    (hp : m.PermEquiv p) (a : Fin ActCount)
    (s u : SlotState sizes A PCount PhaseCount DCount NCount)
    (ha : m.toSlotModel.nonTauStep a s u) :
    m.toSlotModel.nonTauStep (permIdx m.actInfo p a) (m.renameSlotState p s) (m.renameSlotState p u) := by
  let a' := permIdx m.actInfo p a
  obtain ⟨w, hpg, ⟨hwv, hguard⟩, rfl⟩ := ha
  have hmask := m.maskState_rename hp a s
  have hemb := m.embedState_rename hmem hp
    (m.toSlotModel.maskPhase (m.spec.readsPhase a) s.1,
     m.toSlotModel.maskData (m.spec.readsData a) s.2.1,
     maskNat (m.spec.readsNat a) s.2.2)
  have hembW := m.embedState_rename hmem hp w
  have hkeys : envOfKeys (A := A) (m.actKeys a') = renameEnv p (envOfKeys (A := A) (m.actKeys a)) := by
    rw [m.actKeys_rename hp, renameEnv_envOfKeys]
  refine ⟨m.renameSlotState p w, ?_, ⟨(m.phaseValid_rename hp w).mpr hwv, ?_⟩, ?_⟩
  · intro i ph hgp
    simp only [renameSlotState]
    have hgp0 : m.spec.guardPhase a (permIdx m.phaseInfo p.inverse i) = some ph := by
      have h := hp.guardPhase_eq a (permIdx m.phaseInfo p.inverse i)
      rw [permIdx_inverse_right m.phaseInfo_unique (m.phase_cl p)] at h; exact h.symm.trans hgp
    exact hpg (permIdx m.phaseInfo p.inverse i) ph hgp0
  · change evalForm m.ops
      (m.embedState (m.toSlotModel.maskPhase (m.spec.readsPhase a') (m.renameSlotState p s).1,
                     m.toSlotModel.maskData (m.spec.readsData a') (m.renameSlotState p s).2.1,
                     maskNat (m.spec.readsNat a') (m.renameSlotState p s).2.2))
      (m.embedState (m.renameSlotState p w))
      (envOfKeys (m.actKeys a')) (m.actForms (m.actFormId a'))
    rw [hmask, hemb, hembW, hkeys, hp.actFormId_eq a]
    exact (evalForm_equivariant p m.ops _ _ _ _).mpr hguard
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
      · funext k
        let k0 := permIdx m.natInfo p.inverse k
        have hw : m.spec.writesNat a' k = m.spec.writesNat a k0 := by
          have h := hp.writesNat_eq a k0
          rwa [permIdx_inverse_right m.natInfo_unique (m.nat_cl p)] at h
        simp only [renameSlotState]
        change (if m.spec.writesNat a k0 = true then w.2.2 k0 else s.2.2 k0) =
          (if m.spec.writesNat a' k = true then w.2.2 k0 else s.2.2 k0)
        rw [hw]

private theorem safe_rename_of_equiv {p : GroupPerm sizes} (hmem : GeneratedMem m.gens p)
    (hp : m.PermEquiv p) (s : SlotState sizes A PCount PhaseCount DCount NCount) :
    m.toSlotModel.concrete.safe (m.renameSlotState p s) ↔ m.toSlotModel.concrete.safe s := by
  have hobs :
      m.reconstructObsState
        (m.toSlotModel.obsView (m.renameSlotState p s)).1
        (m.toSlotModel.obsView (m.renameSlotState p s)).2.1
        (m.toSlotModel.obsView (m.renameSlotState p s)).2.2 =
      m.renameSlotState p
        (m.reconstructObsState
          (m.toSlotModel.obsView s).1
          (m.toSlotModel.obsView s).2.1
          (m.toSlotModel.obsView s).2.2) := by
    have hpInv := m.permEquiv_inverse hp
    apply Prod.ext
    · funext i
      let i0 := permIdx m.phaseInfo p.inverse i
      have hpa : m.phaseAtomId i = m.phaseAtomId i0 := by
        funext ph; exact (hpInv.phaseAtomId_eq i ph).symm
      have hfn : m.spec.obsPhaseClass i = m.spec.obsPhaseClass i0 := by
        funext ph; exact (hpInv.obsPhaseClass_eq i ph).symm
      simp only [reconstructObsState, SlotModel.obsView, renameSlotState, obsClassRep]
      change ((List.finRange PhaseCount).find? (fun ph => (m.phaseAtomId i ph).isSome && decide (m.spec.obsPhaseClass i ph = m.spec.obsPhaseClass i (s.1 i0)))).getD m.spec.defaultPhase =
        ((List.finRange PhaseCount).find? (fun ph => (m.phaseAtomId i0 ph).isSome && decide (m.spec.obsPhaseClass i0 ph = m.spec.obsPhaseClass i0 (s.1 i0)))).getD m.spec.defaultPhase
      rw [hpa, hfn]
    · apply Prod.ext
      · funext j
        let j0 := permIdx m.dataInfo p.inverse j
        have ho : m.spec.obsData j = m.spec.obsData j0 := (hpInv.obsData_eq j).symm
        simp only [reconstructObsState, SlotModel.obsView, renameSlotState]
        change (if m.spec.obsData j = true then renameVal p (s.2.1 j0) else Val.err) =
          renameVal p (if m.spec.obsData j0 = true then s.2.1 j0 else Val.err)
        rw [ho]; split
        · rfl
        · exact (Val.rename_err (A := A) p).symm
      · funext k
        let k0 := permIdx m.natInfo p.inverse k
        have ho : m.spec.obsNat k = m.spec.obsNat k0 := (hpInv.obsNat_eq k).symm
        simp only [reconstructObsState, SlotModel.obsView, renameSlotState]
        change (if m.spec.obsNat k = true then s.2.2 k0 else 0) =
          (if m.spec.obsNat k0 = true then s.2.2 k0 else 0)
        rw [ho]
  change evalForm m.ops
      (m.embedState (m.reconstructObsState
        (m.toSlotModel.obsView (m.renameSlotState p s)).1
        (m.toSlotModel.obsView (m.renameSlotState p s)).2.1
        (m.toSlotModel.obsView (m.renameSlotState p s)).2.2))
      (m.embedState (m.reconstructObsState
        (m.toSlotModel.obsView (m.renameSlotState p s)).1
        (m.toSlotModel.obsView (m.renameSlotState p s)).2.1
        (m.toSlotModel.obsView (m.renameSlotState p s)).2.2))
      emptyEnv m.obsForm ↔
    evalForm m.ops
      (m.embedState (m.reconstructObsState
        (m.toSlotModel.obsView s).1
        (m.toSlotModel.obsView s).2.1
        (m.toSlotModel.obsView s).2.2))
      (m.embedState (m.reconstructObsState
        (m.toSlotModel.obsView s).1
        (m.toSlotModel.obsView s).2.1
        (m.toSlotModel.obsView s).2.2))
      emptyEnv m.obsForm
  rw [hobs, m.embedState_rename hmem hp]
  have h := evalForm_equivariant p m.ops
    (m.embedState (m.reconstructObsState (m.toSlotModel.obsView s).1 (m.toSlotModel.obsView s).2.1 (m.toSlotModel.obsView s).2.2))
    (m.embedState (m.reconstructObsState (m.toSlotModel.obsView s).1 (m.toSlotModel.obsView s).2.1 (m.toSlotModel.obsView s).2.2))
    emptyEnv m.obsForm
  rwa [renameEnv_empty] at h

/- ===========================================================================
   6. OrbitQuotient + Composed Confluence Theorems
   =========================================================================== -/

private theorem tauAll_rename (p : GroupPerm sizes) (hmem : GeneratedMem m.gens p)
    (s u : SlotState sizes A PCount PhaseCount DCount NCount) (h : m.toSlotModel.tauAll s u) :
    m.toSlotModel.tauAll (m.renameSlotState p s) (m.renameSlotState p u) := by
  have hp := m.generatedMem_permEquiv hmem
  obtain ⟨t, ht⟩ := h
  have hlt : (permIdx m.actInfo p (m.tauAct t)).val < TauCount := (hp.tauClosed _).mpr t.isLt
  exact ⟨⟨(permIdx m.actInfo p (m.tauAct t)).val, hlt⟩, m.tauStep_rename hmem hp t hlt s u ht⟩

private theorem next_rename (p : GroupPerm sizes) (hmem : GeneratedMem m.gens p)
    (s u : SlotState sizes A PCount PhaseCount DCount NCount) (h : m.toSlotModel.concrete.next s u) :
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
    (s : SlotState sizes A PCount PhaseCount DCount NCount) :
    m.toSlotModel.measure (m.renameSlotState p s) = m.toSlotModel.measure s :=
  m.measure_rename (m.generatedMem_permEquiv hmem) s

/-- Unconstrained `ConstrainedSystem` wrapper around `m.toSlotModel.concrete`. -/
def constrainedConcrete : ConstrainedSystem (SlotState sizes A PCount PhaseCount DCount NCount) where
  toSystem := m.toSlotModel.concrete
  initSafe _ := True
  constraint _ := True
  actionConstraint _ _ := True
  actionSafe _ _ := True

/-- Subgroup `OrbitQuotient` over `SlotState` for `generatedSubgroup m.gens`. -/
def orbitQuotient : OrbitQuotient sizes (SlotState sizes A PCount PhaseCount DCount NCount) where
  subgroup := generatedSubgroup m.gens
  system := m.constrainedConcrete
  rename := m.renameSlotState
  rename_identity := m.renameSlotState_identity
  rename_then := m.renameSlotState_then
  rename_inverse := m.renameSlotState_inverse
  next_rename := m.next_rename
  safe_rename := fun _p hp s => m.safe_rename_of_equiv hp (m.generatedMem_permEquiv hp) s
  initSafe_rename := fun _ _ _ => Iff.rfl
  constraint_rename := fun _ _ _ => Iff.rfl
  actionConstraint_rename := fun _ _ _ _ => Iff.rfl
  actionSafe_rename := fun _ _ _ _ => Iff.rfl

def concrete : System (SlotState sizes A PCount PhaseCount DCount NCount) := m.toSlotModel.concrete
def quotient : System (Quotient m.orbitQuotient.setoid) := m.orbitQuotient.reduced
def project (s : SlotState sizes A PCount PhaseCount DCount NCount) : Quotient m.orbitQuotient.setoid :=
  m.orbitQuotient.symProject s
def SlotOrbit (s t : SlotState sizes A PCount PhaseCount DCount NCount) : Prop :=
  m.orbitQuotient.Orbit s t
def tauAll : SlotState sizes A PCount PhaseCount DCount NCount →
    SlotState sizes A PCount PhaseCount DCount NCount → Prop :=
  m.toSlotModel.tauAll
def tauPrio : SlotState sizes A PCount PhaseCount DCount NCount →
    SlotState sizes A PCount PhaseCount DCount NCount → Prop :=
  m.toSlotModel.tauPrio
def measure : SlotState sizes A PCount PhaseCount DCount NCount → Nat :=
  m.toSlotModel.measure
def tauAllQ : Quotient m.orbitQuotient.setoid → Quotient m.orbitQuotient.setoid → Prop :=
  ConfluenceSymRule.tauAllQ m.orbitQuotient m.tauAll
def tauPrioQ (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount) :
    Quotient m.orbitQuotient.setoid → Quotient m.orbitQuotient.setoid → Prop :=
  ConfluenceSymRule.tauPrioQ m.orbitQuotient m.tauPrio rep
def measureQ : Quotient m.orbitQuotient.setoid → Nat :=
  ConfluenceSymRule.measureQ m.orbitQuotient m.measure m.measure_rename_gen
def reduced (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount) :
    System (Quotient m.orbitQuotient.setoid) :=
  ConfluenceRule.reduced m.quotient (m.tauPrioQ rep)

theorem symmetry_certificate : Certificate m.concrete m.quotient m.project :=
  m.orbitQuotient.symmetry_certificate

theorem confluence_certificate : ConfluenceCert m.concrete m.tauAll m.tauPrio m.measure :=
  m.toSlotModel.certificate

theorem quotient_confluence_certificate
    (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount)
    (hRep : ∀ q, m.project (rep q) = q) :
    ConfluenceCert m.quotient m.tauAllQ (m.tauPrioQ rep) m.measureQ :=
  confluence_on_orbit_quotient m.orbitQuotient m.toSlotModel.certificate
    m.tauAll_rename m.measure_rename_gen rep hRep

theorem optimization_correct
    (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount)
    (hRep : ∀ q, m.project (rep q) = q) :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ q, Reachable (m.reduced rep) q → (m.reduced rep).safe q) :=
  composed_safety_iff m.orbitQuotient m.toSlotModel.certificate
    m.tauAll_rename m.measure_rename_gen rep hRep

theorem specification_correct
    (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount)
    (hRep : ∀ q, m.project (rep q) = q) :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ q, Reachable (withStuttering (m.reduced rep)) q → (m.reduced rep).safe q) :=
  composed_specification_iff m.orbitQuotient m.toSlotModel.certificate
    m.tauAll_rename m.measure_rename_gen rep hRep

theorem counterexample_lifts
    (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount)
    (hRep : ∀ q, m.project (rep q) = q)
    {q : Quotient m.orbitQuotient.setoid}
    (hr : Reachable (m.reduced rep) q) (bad : ¬ (m.reduced rep).safe q) :
    ∃ s, Reachable m.concrete s ∧ m.project s = q ∧ ¬ m.concrete.safe s :=
  composed_counterexample_lifts m.orbitQuotient m.toSlotModel.certificate
    m.tauAll_rename m.measure_rename_gen rep hRep hr bad

theorem deadlock_preserved
    (rep : Quotient m.orbitQuotient.setoid → SlotState sizes A PCount PhaseCount DCount NCount)
    (hRep : ∀ q, m.project (rep q) = q) :
    (∃ s, Reachable m.concrete s ∧ ¬ ∃ t, m.concrete.next s t) ↔
    (∃ q, Reachable (m.reduced rep) q ∧ ¬ ∃ r, (m.reduced rep).next q r) :=
  composed_deadlock_iff m.orbitQuotient m.toSlotModel.certificate
    m.tauAll_rename m.measure_rename_gen rep hRep

theorem orbit_key_equivalent (s t : SlotState sizes A PCount PhaseCount DCount NCount) :
    m.project s = m.project t ↔ m.SlotOrbit s t :=
  m.orbitQuotient.orbit_key_equivalent s t

end Model
end
end TlxOptimization.ConfluenceSymRule

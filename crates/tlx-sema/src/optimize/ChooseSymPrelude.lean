/- Shared prelude for choice-irrelevant symmetry certificates
(`ChooseSymCertificate.lean` and `KeyedChooseEquivCertificate.lean`):
- Disjoint-product key permutations (`Permutation`, `Key`, `GroupMask`, `GroupPerm`)
  and cardinality helpers (`allKeys`, `countFin`, `countKeys`),
- Extensional finite sets (`FinSet`),
- Order-dependent `CHOOSE` combinators over arbitrary un-permuted ranking functions
  (`chooseMinBy`, `chooseMinPred`),
- Generic valid-state subtype restriction theorems (`restrictSystem`,
  `restrictConstrained`, `inductive_invariant_of`, `reachable_restrictSystem_iff`,
  `raw_safety_restrictSystem_iff`, `admitted_restrictConstrained_iff`,
  `raw_constrained_safety_restrictConstrained_iff`, `admitted_deadlock_restrict_iff`). -/
set_option autoImplicit false
namespace TlxOptimization.ChooseSymPrelude
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open TlxOptimization

structure Permutation (K : Type) where
  toFun : K → K
  invFun : K → K
  left : ∀ k, invFun (toFun k) = k
  right : ∀ k, toFun (invFun k) = k

def Permutation.identity {K : Type} : Permutation K where
  toFun := id
  invFun := id
  left _ := rfl
  right _ := rfl

def Permutation.inverse {K : Type} (p : Permutation K) : Permutation K where
  toFun := p.invFun
  invFun := p.toFun
  left := p.right
  right := p.left

def Permutation.then {K : Type} (p q : Permutation K) : Permutation K where
  toFun := fun k => q.toFun (p.toFun k)
  invFun := fun k => p.invFun (q.invFun k)
  left k := by simp only [p.left, q.left]
  right k := by simp only [p.right, q.right]

abbrev Key {d : Nat} (sizes : Fin d → Nat) := Sigma (fun g : Fin d => Fin (sizes g))
abbrev GroupMask (d : Nat) := Fin d → Bool
abbrev GroupPerm {d : Nat} (sizes : Fin d → Nat) := ∀ g : Fin d, Permutation (Fin (sizes g))

instance instDecidableEqKey {d : Nat} {sizes : Fin d → Nat} : DecidableEq (Key sizes)
  | ⟨g1, i1⟩, ⟨g2, i2⟩ =>
    if h : g1 = g2 then
      by
        subst h
        exact if hi : i1 = i2 then isTrue (congrArg (Sigma.mk g1) hi)
        else isFalse (fun heq => by cases heq; exact hi rfl)
    else
      isFalse (fun heq => by cases heq; exact h rfl)

def GroupPerm.identity {d : Nat} {sizes : Fin d → Nat} : GroupPerm sizes :=
  fun _ => Permutation.identity

def GroupPerm.inverse {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) : GroupPerm sizes :=
  fun g => (p g).inverse

def GroupPerm.then {d : Nat} {sizes : Fin d → Nat} (p q : GroupPerm sizes) : GroupPerm sizes :=
  fun g => (p g).then (q g)

def GroupPerm.toFun {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) (k : Key sizes) : Key sizes :=
  ⟨k.1, (p k.1).toFun k.2⟩

def GroupPerm.invFun {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) (k : Key sizes) : Key sizes :=
  ⟨k.1, (p k.1).invFun k.2⟩

@[simp] theorem GroupPerm.toFun_fst {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) (k : Key sizes) :
    (p.toFun k).1 = k.1 := rfl

@[simp] theorem GroupPerm.invFun_fst {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) (k : Key sizes) :
    (p.invFun k).1 = k.1 := rfl

theorem GroupPerm.left {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) (k : Key sizes) :
    p.invFun (p.toFun k) = k := by
  cases k with
  | mk g i => simp only [GroupPerm.toFun, GroupPerm.invFun, (p g).left]

theorem GroupPerm.right {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) (k : Key sizes) :
    p.toFun (p.invFun k) = k := by
  cases k with
  | mk g i => simp only [GroupPerm.toFun, GroupPerm.invFun, (p g).right]

theorem GroupPerm.injective {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) {x y : Key sizes} :
    p.toFun x = p.toFun y ↔ x = y := by
  constructor
  · intro h
    have := congrArg p.invFun h
    simpa only [p.left] using this
  · intro h; exact congrArg p.toFun h

theorem GroupPerm.inv_injective {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) {x y : Key sizes} :
    p.invFun x = p.invFun y ↔ x = y := by
  constructor
  · intro h
    have := congrArg p.toFun h
    simpa only [p.right] using this
  · intro h; exact congrArg p.invFun h

def allKeys {d : Nat} (sizes : Fin d → Nat) : List (Key sizes) :=
  (List.finRange d).flatMap (fun g => (List.finRange (sizes g)).map (fun i => ⟨g, i⟩))

theorem mem_allKeys {d : Nat} {sizes : Fin d → Nat} (k : Key sizes) : k ∈ allKeys sizes := by
  rcases k with ⟨g, i⟩
  simp only [allKeys, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨g, i, rfl⟩

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    rw [List.map_cons, List.nodup_cons]
    have h1 := List.nodup_cons.mp h
    constructor
    · intro hm
      rcases List.mem_map.mp hm with ⟨x, hx, hfx⟩
      exact h1.1 (hinj x a hfx ▸ hx)
    · exact nodup_map_inj hinj h1.2

theorem nodup_flatMap_disjoint {α β : Type} {f : α → List β} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, (f a).Nodup) →
      (∀ a1 ∈ l, ∀ a2 ∈ l, ∀ b, b ∈ f a1 → b ∈ f a2 → a1 = a2) →
      (l.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: t, hnd, hfn, hdisj => by
    rw [List.flatMap_cons, List.nodup_append]
    have ⟨ha_not_t, ht_nd⟩ := List.nodup_cons.mp hnd
    refine ⟨hfn a (List.mem_cons_self ..), nodup_flatMap_disjoint ht_nd
      (fun x hx => hfn x (List.mem_cons_of_mem a hx))
      (fun x hx y hy b hbx hby => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) b hbx hby), ?_⟩
    intro b1 hba b2 hbt hb_eq
    subst hb_eq
    rcases List.mem_flatMap.mp hbt with ⟨a2, ha2, hba2⟩
    have heq := hdisj a (List.mem_cons_self ..) a2 (List.mem_cons_of_mem a ha2) b1 hba hba2
    exact ha_not_t (heq ▸ ha2)

theorem nodup_allKeys {d : Nat} (sizes : Fin d → Nat) : (allKeys sizes).Nodup := by
  unfold allKeys
  apply nodup_flatMap_disjoint (List.nodup_finRange d)
  · intro g _
    exact nodup_map_inj (fun i1 i2 h => by cases h; rfl) (List.nodup_finRange (sizes g))
  · intro g1 _ g2 _ b hb1 hb2
    rcases List.mem_map.mp hb1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hb2 with ⟨_, _, heq⟩
    cases heq
    rfl

theorem nodup_length_eq {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) → l1.length = l2.length
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, heq => absurd ((heq b).mpr (by simp)) (by simp)
  | a :: t, l2, h1, h2, heq => by
    have ha_not_t : a ∉ t := (List.nodup_cons.mp h1).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp h1).2
    have ha_l2 : a ∈ l2 := (heq a).mp (by simp)
    have hlen : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha_l2]
      exact Nat.sub_add_cancel (List.length_pos_of_mem ha_l2)
    have hnd_erase : (l2.erase a).Nodup := h2.erase a
    have ih := nodup_length_eq ht_nd hnd_erase (fun x => by
      constructor
      · intro hx
        have hne : x ≠ a := fun h => ha_not_t (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr ((heq x).mp (List.mem_cons_of_mem a hx))
      · intro hx
        have hne : x ≠ a := fun h => (List.Nodup.not_mem_erase h2) (h ▸ hx)
        have hx2 : x ∈ l2 := List.mem_of_mem_erase hx
        rcases List.mem_cons.mp ((heq x).mpr hx2) with rfl | hxt
        · exact absurd rfl hne
        · exact hxt)
    simp only [List.length_cons, ih, hlen]

theorem sum_erase_mem {α : Type} [DecidableEq α] (f : α → Int) :
    ∀ {l : List α} {a : α}, a ∈ l → f a + ((l.erase a).map f).sum = (l.map f).sum
  | [], _, h => nomatch h
  | b :: t, a, h => by
    by_cases hab : b = a
    · subst hab
      simp only [List.erase_cons_head, List.map_cons, List.sum_cons]
    · have hat : a ∈ t := by
        rcases List.mem_cons.mp h with rfl | ht
        · exact absurd rfl hab
        · exact ht
      have hne : ¬ (b == a) = true := by intro heq; exact hab (eq_of_beq heq)
      rw [List.erase_cons_tail hne, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      have ih := sum_erase_mem f hat
      omega

theorem nodup_sum_eq {α : Type} [DecidableEq α] (f : α → Int) :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) → (l1.map f).sum = (l2.map f).sum
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, heq => absurd ((heq b).mpr (by simp)) (by simp)
  | a :: t, l2, h1, h2, heq => by
    have ha_not_t : a ∉ t := (List.nodup_cons.mp h1).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp h1).2
    have ha_l2 : a ∈ l2 := (heq a).mp (by simp)
    have hnd_erase : (l2.erase a).Nodup := h2.erase a
    have ih := nodup_sum_eq f ht_nd hnd_erase (fun x => by
      constructor
      · intro hx
        have hne : x ≠ a := fun h => ha_not_t (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr ((heq x).mp (List.mem_cons_of_mem a hx))
      · intro hx
        have hne : x ≠ a := fun h => (List.Nodup.not_mem_erase h2) (h ▸ hx)
        have hx2 : x ∈ l2 := List.mem_of_mem_erase hx
        rcases List.mem_cons.mp ((heq x).mpr hx2) with rfl | hxt
        · exact absurd rfl hne
        · exact hxt)
    simp only [List.map_cons, List.sum_cons, ih]
    exact sum_erase_mem f ha_l2

def countFin (n : Nat) (f : Fin n → Bool) : Nat :=
  ((List.finRange n).filter f).length

theorem countFin_rename {n : Nat} (q : Permutation (Fin n)) (f : Fin n → Bool) :
    countFin n (fun i => f (q.invFun i)) = countFin n f := by
  unfold countFin
  let l1 := (List.finRange n).filter (fun i => f (q.invFun i))
  let l2 := (List.finRange n).filter f
  have h1 : l1.Nodup := (List.nodup_finRange n).filter _
  have h2 : l2.Nodup := (List.nodup_finRange n).filter _
  have hmap : (l1.map q.invFun).Nodup :=
    nodup_map_inj (fun x y h => by have := congrArg q.toFun h; simpa only [q.right] using this) h1
  have hlen := nodup_length_eq hmap h2 (fun x => by
    simp only [l1, l2, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨q.toFun x, by simpa only [q.left] using hx, q.left x⟩)
  simpa only [List.length_map] using hlen

def countKeys {d : Nat} (sizes : Fin d → Nat) (mask : GroupMask d) (pred : Key sizes → Bool) : Nat :=
  ((List.finRange d).map (fun g => if mask g then countFin (sizes g) (fun i => pred ⟨g, i⟩) else 0)).sum

theorem countKeys_rename {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes)
    (mask : GroupMask d) (pred : Key sizes → Bool) :
    countKeys sizes mask (fun k => pred (p.invFun k)) = countKeys sizes mask pred := by
  unfold countKeys
  congr 1
  apply List.map_congr_left
  intro g _
  cases mask g
  · rfl
  · exact countFin_rename (p g) (fun i => pred ⟨g, i⟩)

-- Order-dependent CHOOSE over an arbitrary un-permuted ranking function.
def chooseMinBy {α : Type} (rank : α → Nat) : List α → Option α
  | [] => none
  | x :: xs =>
      match chooseMinBy rank xs with
      | none => some x
      | some y => if rank x ≤ rank y then some x else some y

theorem chooseMinBy_eq_none {α : Type} (rank : α → Nat) :
    ∀ (l : List α), chooseMinBy rank l = none ↔ l = []
  | [] => by simp [chooseMinBy]
  | x :: xs => by
    unfold chooseMinBy
    cases hm : chooseMinBy rank xs with
    | none => simp
    | some y =>
      by_cases hle : rank x ≤ rank y <;> simp [hle]

theorem chooseMinBy_mem {α : Type} (rank : α → Nat) :
    ∀ {l : List α} {z : α}, chooseMinBy rank l = some z → z ∈ l
  | [], _, h => nomatch h
  | x :: xs, z, h => by
    unfold chooseMinBy at h
    cases hm : chooseMinBy rank xs with
    | none =>
      simp only [hm] at h
      injection h with hxz
      exact hxz ▸ List.mem_cons_self ..
    | some y =>
      simp only [hm] at h
      by_cases hle : rank x ≤ rank y
      · simp only [hle, ↓reduceIte] at h
        injection h with hxz
        exact hxz ▸ List.mem_cons_self ..
      · simp only [hle, ↓reduceIte] at h
        injection h with hyz
        exact List.mem_cons_of_mem x (chooseMinBy_mem rank (hyz ▸ hm))

-- Extensional finite sets (quotient of lists by element membership).
def listSetRel {α : Type} (l1 l2 : List α) : Prop :=
  ∀ x, x ∈ l1 ↔ x ∈ l2

def listSetoid (α : Type) : Setoid (List α) where
  r := listSetRel
  iseqv := {
    refl := fun _ _ => Iff.rfl
    symm := fun h x => (h x).symm
    trans := fun h1 h2 x => (h1 x).trans (h2 x)
  }

def FinSet (α : Type) : Type := Quotient (listSetoid α)

namespace FinSet

def ofList {α : Type} (l : List α) : FinSet α := Quotient.mk (listSetoid α) l

def mem {α : Type} (x : α) (s : FinSet α) : Prop :=
  Quotient.liftOn s (fun l => x ∈ l) (fun _ _ h => propext (h x))

instance {α : Type} : Membership α (FinSet α) := ⟨fun s x => FinSet.mem x s⟩

theorem mem_ofList {α : Type} {x : α} {l : List α} : x ∈ ofList l ↔ x ∈ l := Iff.rfl

theorem ext {α : Type} {s1 s2 : FinSet α} (h : ∀ x, x ∈ s1 ↔ x ∈ s2) : s1 = s2 := by
  induction s1 using Quotient.ind with
  | _ l1 =>
    induction s2 using Quotient.ind with
    | _ l2 => exact Quotient.sound h

def empty {α : Type} : FinSet α := ofList []

def singleton {α : Type} (x : α) : FinSet α := ofList [x]

def insert {α : Type} (x : α) (s : FinSet α) : FinSet α :=
  Quotient.liftOn s (fun l => ofList (x :: l)) (fun _ _ h =>
    Quotient.sound (fun y => by simp only [List.mem_cons, h y]))

theorem not_mem_empty {α : Type} {x : α} : x ∉ (empty : FinSet α) := by
  intro h; exact List.not_mem_nil h

theorem mem_singleton {α : Type} {x y : α} : x ∈ singleton y ↔ x = y := by
  simp only [singleton, mem_ofList, List.mem_singleton]

theorem mem_insert {α : Type} {x y : α} {s : FinSet α} :
    x ∈ insert y s ↔ x = y ∨ x ∈ s := by
  induction s using Quotient.ind with
  | _ l => exact List.mem_cons

theorem insert_idem {α : Type} (x : α) (s : FinSet α) :
    insert x (insert x s) = insert x s := by
  apply ext; intro y
  simp only [mem_insert]
  constructor
  · rintro (rfl | rfl | hs)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr hs
  · intro h; exact Or.inr h

theorem insert_comm {α : Type} (x y : α) (s : FinSet α) :
    insert x (insert y s) = insert y (insert x s) := by
  apply ext; intro z
  simp only [mem_insert]
  constructor
  · rintro (rfl | rfl | hs)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hs)
  · rintro (rfl | rfl | hs)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hs)

def isEmpty {α : Type} (s : FinSet α) : Bool :=
  Quotient.liftOn s (fun l => l.isEmpty) (fun l1 l2 h => by
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
    constructor
    · intro h1 x hx; exact h1 x ((h x).mpr hx)
    · intro h2 x hx; exact h2 x ((h x).mp hx))

theorem isEmpty_iff {α : Type} {s : FinSet α} :
    s.isEmpty = true ↔ s = empty := by
  induction s using Quotient.ind with
  | _ l =>
    change l.isEmpty = true ↔ Quotient.mk (listSetoid α) l = empty
    rw [List.isEmpty_iff]
    constructor
    · intro hl; subst hl; rfl
    · intro heq
      have h := Quotient.exact heq
      rw [List.eq_nil_iff_forall_not_mem]
      intro x hx
      exact List.not_mem_nil ((h x).mp hx)

def all {α : Type} (p : α → Bool) (s : FinSet α) : Bool :=
  Quotient.liftOn s (fun l => l.all p) (fun l1 l2 h => by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro h1 x hx; exact h1 x ((h x).mpr hx)
    · intro h2 x hx; exact h2 x ((h x).mp hx))

theorem all_eq_true {α : Type} {p : α → Bool} {s : FinSet α} :
    s.all p = true ↔ ∀ x, x ∈ s → p x = true := by
  induction s using Quotient.ind with
  | _ l => exact List.all_eq_true

def any {α : Type} (p : α → Bool) (s : FinSet α) : Bool :=
  Quotient.liftOn s (fun l => l.any p) (fun l1 l2 h => by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨x, hx, hp⟩; exact ⟨x, (h x).mp hx, hp⟩
    · rintro ⟨x, hx, hp⟩; exact ⟨x, (h x).mpr hx, hp⟩)

theorem any_eq_true {α : Type} {p : α → Bool} {s : FinSet α} :
    s.any p = true ↔ ∃ x, x ∈ s ∧ p x = true := by
  induction s using Quotient.ind with
  | _ l => exact List.any_eq_true

end FinSet

private theorem exists_min_nat (Q : Nat → Prop) :
    ∀ n, Q n → ∃ m, Q m ∧ ∀ k < m, ¬ Q k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hlt : ∃ k, k < n ∧ Q k
    · rcases hlt with ⟨k, hkn, hqk⟩
      exact ih k hkn hqk
    · exact ⟨n, hn, fun k hkn hqk => hlt ⟨k, hkn, hqk⟩⟩

-- Order-dependent CHOOSE over an extensional predicate using an arbitrary un-permuted ranking.
def chooseMinPred {α : Type} (rank : α → Nat) (P : α → Prop) : Option α := by
  classical
  exact if h : ∃ x, P x then
    let x0 := Classical.choose h
    have hmin : ∃ m, (∃ x, P x ∧ rank x = m) ∧ ∀ k < m, ¬ (∃ x, P x ∧ rank x = k) :=
      exists_min_nat (fun m => ∃ x, P x ∧ rank x = m) (rank x0) ⟨x0, Classical.choose_spec h, rfl⟩
    some (Classical.choose (Classical.choose_spec hmin).1)
  else none

theorem chooseMinPred_eq_none {α : Type} (rank : α → Nat) (P : α → Prop) :
    chooseMinPred rank P = none ↔ ∀ x, ¬ P x := by
  classical
  unfold chooseMinPred
  split
  · rename_i h
    constructor
    · intro hnone; nomatch hnone
    · intro hfa; rcases h with ⟨x, hx⟩; exact absurd hx (hfa x)
  · rename_i h
    constructor
    · intro _ x hx; exact h ⟨x, hx⟩
    · intro _; rfl

theorem chooseMinPred_mem {α : Type} (rank : α → Nat) {P : α → Prop} {z : α}
    (h : chooseMinPred rank P = some z) : P z := by
  classical
  unfold chooseMinPred at h
  split at h
  · rename_i hex
    injection h with hzeq
    subst hzeq
    let x0 := Classical.choose hex
    have hmin : ∃ m, (∃ x, P x ∧ rank x = m) ∧ ∀ k < m, ¬ (∃ x, P x ∧ rank x = k) :=
      exists_min_nat (fun m => ∃ x, P x ∧ rank x = m) (rank x0) ⟨x0, Classical.choose_spec hex, rfl⟩
    exact (Classical.choose_spec (Classical.choose_spec hmin).1).1
  · nomatch h

-- Generic valid-state subtype restriction machinery shared across inductive symmetry certificates.
section ValidRestriction

def restrictSystem {S : Type} (raw : System S) (valid : S → Prop) : System { s : S // valid s } where
  initial s := raw.initial s.val
  next s t := raw.next s.val t.val
  safe s := raw.safe s.val

def restrictConstrained {S : Type} (raw : ConstrainedSystem S) (valid : S → Prop) :
    ConstrainedSystem { s : S // valid s } where
  toSystem := restrictSystem raw.toSystem valid
  initSafe s := raw.initSafe s.val
  constraint s := raw.constraint s.val
  actionConstraint s t := raw.actionConstraint s.val t.val
  actionSafe s t := raw.actionSafe s.val t.val

theorem inductive_invariant_of {S : Type} {raw : System S} {valid : S → Prop}
    (hinit : ∀ s, raw.initial s → valid s)
    (hnext : ∀ s t, valid s → raw.next s t → valid t) :
    ∀ s, Reachable raw s → valid s := by
  intro s hr
  induction hr with
  | initial hi => exact hinit _ hi
  | step _ hn ih => exact hnext _ _ ih hn

theorem reachable_restrictSystem_iff {S : Type} {raw : System S} {valid : S → Prop}
    (hinit : ∀ s, raw.initial s → valid s)
    (hnext : ∀ s t, valid s → raw.next s t → valid t)
    (s : { s : S // valid s }) :
    Reachable (restrictSystem raw valid) s ↔ Reachable raw s.val := by
  constructor
  · intro hr
    induction hr with
    | initial hi => exact .initial hi
    | step _ hn ih => exact .step ih hn
  · intro hr
    have lift : ∀ {st : S}, Reachable raw st → ∀ (hv : valid st), Reachable (restrictSystem raw valid) ⟨st, hv⟩ := by
      intro st hst
      induction hst with
      | initial hi => intro hv; exact .initial hi
      | @step x y hx hn ih =>
        intro hvy
        have hvx := inductive_invariant_of hinit hnext x hx
        exact .step (ih hvx) hn
    exact lift hr s.property

theorem raw_safety_restrictSystem_iff {S : Type} {raw : System S} {valid : S → Prop}
    (hinit : ∀ s, raw.initial s → valid s)
    (hnext : ∀ s t, valid s → raw.next s t → valid t) :
    (∀ st : S, Reachable raw st → raw.safe st) ↔
    (∀ s : { s : S // valid s }, Reachable (restrictSystem raw valid) s → (restrictSystem raw valid).safe s) := by
  constructor
  · intro h s hs
    exact h s.val ((reachable_restrictSystem_iff hinit hnext s).mp hs)
  · intro h st hst
    have hv := inductive_invariant_of hinit hnext st hst
    exact h ⟨st, hv⟩ ((reachable_restrictSystem_iff hinit hnext ⟨st, hv⟩).mpr hst)

theorem admitted_restrictConstrained_iff {S : Type} {raw : ConstrainedSystem S} {valid : S → Prop}
    (hinit : ∀ s, raw.toSystem.initial s → valid s)
    (hnext : ∀ s t, valid s → raw.toSystem.next s t → valid t)
    (s : { s : S // valid s }) :
    AdmittedReachable (restrictConstrained raw valid) s ↔ AdmittedReachable raw s.val := by
  constructor
  · intro hr
    induction hr with
    | initial hi hc => exact .initial hi hc
    | step _ hn hc hac ih => exact .step ih hn hc hac
  · intro hr
    have lift : ∀ {st : S}, AdmittedReachable raw st →
        ∀ (hv : valid st), AdmittedReachable (restrictConstrained raw valid) ⟨st, hv⟩ := by
      intro st hst
      induction hst with
      | initial hi hc => intro hv; exact .initial hi hc
      | @step x y hx hn hc hac ih =>
        intro hvy
        have hvx := inductive_invariant_of hinit hnext x (admitted_implies_reachable raw hx)
        exact .step (ih hvx) hn hc hac
    exact lift hr s.property

theorem raw_constrained_safety_restrictConstrained_iff {S : Type} {raw : ConstrainedSystem S} {valid : S → Prop}
    (hinit : ∀ s, raw.toSystem.initial s → valid s)
    (hnext : ∀ s t, valid s → raw.toSystem.next s t → valid t) :
    ConstrainedSafe raw ↔ ConstrainedSafe (restrictConstrained raw valid) := by
  constructor
  · rintro ⟨hInit, hStep⟩
    refine ⟨fun s hs => hInit s.val hs,
      fun s t hs hst => hStep s.val t.val ((admitted_restrictConstrained_iff hinit hnext s).mp hs) hst⟩
  · rintro ⟨hInit, hStep⟩
    constructor
    · intro st hi
      exact hInit ⟨st, hinit st hi⟩ hi
    · intro st t hs hst
      have hvst := inductive_invariant_of hinit hnext st (admitted_implies_reachable raw hs)
      have hvt := hnext st t hvst hst
      exact hStep ⟨st, hvst⟩ ⟨t, hvt⟩ ((admitted_restrictConstrained_iff hinit hnext ⟨st, hvst⟩).mpr hs) hst

theorem admitted_deadlock_restrict_iff {S : Type} {raw : ConstrainedSystem S} {valid : S → Prop}
    (hinit : ∀ s, raw.toSystem.initial s → valid s)
    (hnext : ∀ s t, valid s → raw.toSystem.next s t → valid t) :
    (∃ s : S, AdmittedReachable raw s ∧ ¬ ∃ t : S, raw.next s t) ↔
    (∃ s : { s : S // valid s }, AdmittedReachable (restrictConstrained raw valid) s ∧
      ¬ ∃ t : { s : S // valid s }, (restrictConstrained raw valid).next s t) := by
  constructor
  · rintro ⟨s, hs, hno⟩
    have hvs := inductive_invariant_of hinit hnext s (admitted_implies_reachable raw hs)
    exact ⟨⟨s, hvs⟩, (admitted_restrictConstrained_iff hinit hnext ⟨s, hvs⟩).mpr hs, fun ⟨t, ht⟩ => hno ⟨t.val, ht⟩⟩
  · rintro ⟨s, hs, hno⟩
    refine ⟨s.val, (admitted_restrictConstrained_iff hinit hnext s).mp hs, fun ⟨t, ht⟩ => ?_⟩
    have hvt := hnext s.val t s.property ht
    exact hno ⟨⟨t, hvt⟩, ht⟩

theorem restrict_optimization_correct {S A : Type} {raw : System S} {valid : S → Prop}
    {red : System A} {proj : { s : S // valid s } → A}
    (hinit : ∀ s, raw.initial s → valid s)
    (hnext : ∀ s t, valid s → raw.next s t → valid t)
    (cert : Certificate (restrictSystem raw valid) red proj) :
    (∀ st : S, Reachable raw st → raw.safe st) ↔
    (∀ a, Reachable red a → red.safe a) :=
  (raw_safety_restrictSystem_iff hinit hnext).trans (safety_iff cert)

theorem restrict_specification_correct {S A : Type} {raw : System S} {valid : S → Prop}
    {red : System A} {proj : { s : S // valid s } → A}
    (hinit : ∀ s, raw.initial s → valid s)
    (hnext : ∀ s t, valid s → raw.next s t → valid t)
    (cert : Certificate (restrictSystem raw valid) red proj) :
    (∀ st : S, Reachable (withStuttering raw) st → raw.safe st) ↔
    (∀ a, Reachable (withStuttering red) a → red.safe a) := by
  simpa only [stuttering_reachable_iff] using restrict_optimization_correct hinit hnext cert

theorem restrict_counterexample_lifts {S A : Type} {raw : System S} {valid : S → Prop}
    {red : System A} {proj : { s : S // valid s } → A}
    (hinit : ∀ s, raw.initial s → valid s)
    (hnext : ∀ s t, valid s → raw.next s t → valid t)
    (cert : Certificate (restrictSystem raw valid) red proj)
    {a} (ha : Reachable red a) (bad : ¬ red.safe a) :
    ∃ s : { s : S // valid s }, Reachable raw s.val ∧ proj s = a ∧ ¬ raw.safe s.val := by
  obtain ⟨s, hs, he⟩ := reachable_backward cert ha
  refine ⟨s, (reachable_restrictSystem_iff hinit hnext s).mp hs, he, ?_⟩
  intro good
  apply bad
  rw [← he]
  exact (cert.observe s).mp good

theorem restrict_deadlock_preserved {S A : Type} {raw : System S} {valid : S → Prop}
    {red : System A} {proj : { s : S // valid s } → A}
    (hnext : ∀ s t, valid s → raw.next s t → valid t)
    (cert : Certificate (restrictSystem raw valid) red proj)
    (s : { s : S // valid s }) :
    (¬ ∃ t : S, raw.next s.val t) ↔ (¬ ∃ a, red.next (proj s) a) := by
  constructor
  · intro noStep ⟨a, ha⟩
    obtain ⟨t, ht, _⟩ := (cert.next s a).mp ha
    exact noStep ⟨t.val, ht⟩
  · intro noStep ⟨t, ht⟩
    have hvt := hnext s.val t s.property ht
    exact noStep ⟨proj ⟨t, hvt⟩, (cert.next s _).mpr ⟨⟨t, hvt⟩, ht, rfl⟩⟩

theorem restrict_constrained_optimization_correct {S A : Type} {raw : ConstrainedSystem S}
    {valid : S → Prop} {red : ConstrainedSystem A} {proj : { s : S // valid s } → A}
    (hinit : ∀ s, raw.toSystem.initial s → valid s)
    (hnext : ∀ s t, valid s → raw.toSystem.next s t → valid t)
    (ccert : ConstrainedCertificate (restrictConstrained raw valid) red proj) :
    ConstrainedSafe raw ↔ ConstrainedSafe red :=
  (raw_constrained_safety_restrictConstrained_iff hinit hnext).trans (constrained_safety_iff ccert)

theorem restrict_constrained_step_counterexample_lifts {S A : Type} {raw : ConstrainedSystem S}
    {valid : S → Prop} {red : ConstrainedSystem A} {proj : { s : S // valid s } → A}
    (hinit : ∀ s, raw.toSystem.initial s → valid s)
    (hnext : ∀ s t, valid s → raw.toSystem.next s t → valid t)
    (ccert : ConstrainedCertificate (restrictConstrained raw valid) red proj)
    {a b} (ha : AdmittedReachable red a) (hab : red.next a b)
    (bad : ¬ (red.safe b ∧ red.actionSafe a b)) :
    ∃ s t : { s : S // valid s }, AdmittedReachable raw s.val ∧ raw.next s.val t.val ∧
      proj s = a ∧ proj t = b ∧ ¬ (raw.safe t.val ∧ raw.actionSafe s.val t.val) := by
  obtain ⟨s, t, hs, hst, hps, hpt, hbad⟩ :=
    TlxOptimization.constrained_step_counterexample_lifts ccert ha hab bad
  exact ⟨s, t, (admitted_restrictConstrained_iff hinit hnext s).mp hs, hst, hps, hpt, hbad⟩

theorem restrict_admitted_deadlock_preserved {S A : Type} {raw : ConstrainedSystem S}
    {valid : S → Prop} {red : ConstrainedSystem A} {proj : { s : S // valid s } → A}
    (hinit : ∀ s, raw.toSystem.initial s → valid s)
    (hnext : ∀ s t, valid s → raw.toSystem.next s t → valid t)
    (ccert : ConstrainedCertificate (restrictConstrained raw valid) red proj) :
    (∃ s : S, AdmittedReachable raw s ∧ ¬ ∃ t : S, raw.next s t) ↔
    (∃ a, AdmittedReachable red a ∧ ¬ ∃ b, red.next a b) :=
  (admitted_deadlock_restrict_iff hinit hnext).trans (constrained_deadlock_iff ccert)

end ValidRestriction

end
end TlxOptimization.ChooseSymPrelude

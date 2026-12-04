/- Shared finite-set carrier (`FinSet`) and list deduplication / nodup-length
   lemmas reused across symmetry (`Keyed`, `EquivSym`, `ChooseSym`) and
   tau-confluence (`Confluence`) Lean certificates. -/
set_option autoImplicit false
namespace TlxOptimization

def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: t => if a ∈ t then dedupList t else a :: dedupList t

theorem mem_dedupList {α : Type} [DecidableEq α] {l : List α} {x : α} :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => exact Iff.rfl
  | cons a t ih =>
    simp only [dedupList]
    split
    · case isTrue h =>
      rw [ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem a hx
      · intro hx; rcases List.mem_cons.mp hx with rfl | ht
        · exact h
        · exact ht
    · case isFalse _ =>
      simp only [List.mem_cons, ih]

theorem nodup_dedupList {α : Type} [DecidableEq α] (l : List α) : (dedupList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [dedupList]
    split
    · exact ih
    · case isFalse h =>
      rw [List.nodup_cons]
      exact ⟨fun hm => h (mem_dedupList.mp hm), ih⟩

theorem dedupList_length_le {α : Type} [DecidableEq α] (l : List α) : (dedupList l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupList]
  | cons a t ih =>
    simp only [dedupList, List.length_cons]
    split
    · omega
    · simp only [List.length_cons]; omega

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
end TlxOptimization

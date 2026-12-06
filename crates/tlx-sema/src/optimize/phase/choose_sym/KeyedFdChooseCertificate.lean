/- Keyed functional-dependency choice-irrelevant symmetry rule IR over disjoint
products of full permutation groups.
Models order-dependent CHOOSE explicitly via arbitrary un-permuted ranking
functions (`recRank`, `intRank`) with zero symmetry assumptions on tie-breakers.
Proves inductive keyed functional-dependency invariants (`oneShotGuard`,
`msgKeyedUniformVal`, `provMapWitness`, `derivedTagWitness`) from the lowered
initialization and transition branches before discharging projected message
CHOOSE and extremum-fold obligations, preserving empty-witness (`none`) errors
across both guards and observations. -/
set_option autoImplicit false

-- Specialized `FinSet` operations extending `ChooseSymPrelude.FinSet`.
namespace TlxOptimization.ChooseSymPrelude.FinSet
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section

def map {α β : Type} (f : α → β) (s : FinSet α) : FinSet β :=
  Quotient.liftOn s (fun l => ofList (l.map f)) (fun _ _ h =>
    Quotient.sound (fun y => by
      simp only [List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, (h x).mp hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, (h x).mpr hx, rfl⟩))

theorem mem_map {α β : Type} {f : α → β} {s : FinSet α} {y : β} :
    y ∈ s.map f ↔ ∃ x, x ∈ s ∧ f x = y := by
  induction s using Quotient.ind with
  | _ l => exact List.mem_map

theorem mem_map_bij {α β : Type} {f : α → β} {g : β → α}
    (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x) (s : FinSet α) (y : β) :
    y ∈ s.map f ↔ g y ∈ s := by
  rw [mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [hgf]
  · intro h; exact ⟨g y, h, hfg y⟩

theorem map_id {α : Type} (s : FinSet α) : s.map id = s := by
  apply ext; intro x
  simp only [mem_map, id_eq, exists_eq_right]

theorem map_comp {α β γ : Type} (f : α → β) (g : β → γ) (s : FinSet α) :
    (s.map f).map g = s.map (fun x => g (f x)) := by
  apply ext; intro z
  simp only [mem_map]
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩

theorem map_empty {α β : Type} (f : α → β) : (empty : FinSet α).map f = empty := rfl

theorem map_insert {α β : Type} (f : α → β) (x : α) (s : FinSet α) :
    (insert x s).map f = insert (f x) (s.map f) := by
  apply ext; intro y
  simp only [mem_map, mem_insert]
  constructor
  · rintro ⟨z, rfl | hz, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨z, hz, rfl⟩
  · rintro (rfl | ⟨z, hz, rfl⟩)
    · exact ⟨x, Or.inl rfl, rfl⟩
    · exact ⟨z, Or.inr hz, rfl⟩

def filter {α : Type} (p : α → Bool) (s : FinSet α) : FinSet α :=
  Quotient.liftOn s (fun l => ofList (l.filter p)) (fun _ _ h =>
    Quotient.sound (fun y => by simp only [List.mem_filter, h y]))

theorem mem_filter {α : Type} {p : α → Bool} {s : FinSet α} {x : α} :
    x ∈ s.filter p ↔ x ∈ s ∧ p x = true := by
  induction s using Quotient.ind with
  | _ l => exact List.mem_filter

end
end TlxOptimization.ChooseSymPrelude.FinSet

namespace TlxOptimization.KeyedFdChooseRule
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open TlxOptimization ChooseSymPrelude

-- Recursive CHOOSE-based integer extremum fold (Maximum / Minimum) via arbitrary `intRank`.
def extOp (isMax : Bool) (a b : Int) : Int :=
  if isMax then max a b else min a b

theorem extOp_comm (isMax : Bool) (a b : Int) : extOp isMax a b = extOp isMax b a := by
  cases isMax <;> simp only [extOp, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem extOp_assoc (isMax : Bool) (a b c : Int) :
    extOp isMax (extOp isMax a b) c = extOp isMax a (extOp isMax b c) := by
  cases isMax <;> simp only [extOp, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem extOp_idem (isMax : Bool) (a : Int) : extOp isMax a a = a := by
  cases isMax <;> simp only [extOp, Bool.false_eq_true, ↓reduceIte] <;> omega

def chooseFoldExtAux (isMax : Bool) (intRank : Int → Nat) (base : Int) : Nat → List Int → Int
  | 0, _ => base
  | fuel + 1, l =>
      match chooseMinBy intRank l with
      | none => base
      | some n => extOp isMax n (chooseFoldExtAux isMax intRank base fuel (l.filter (fun x => !decide (x = n))))

private theorem foldl_extOp_shift (isMax : Bool) :
    ∀ (l : List Int) (a b : Int),
      l.foldl (extOp isMax) (extOp isMax a b) = extOp isMax a (l.foldl (extOp isMax) b)
  | [], _, _ => rfl
  | x :: xs, a, b => by
    simp only [List.foldl_cons, extOp_assoc, foldl_extOp_shift isMax xs]

private theorem foldl_extOp_idem_mem (isMax : Bool) :
    ∀ (l : List Int) (x acc : Int), x ∈ l →
      extOp isMax x (l.foldl (extOp isMax) acc) = l.foldl (extOp isMax) acc
  | [], _, _, h => nomatch h
  | a :: xs, x, acc, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hxs
    · rw [← foldl_extOp_shift isMax xs x (extOp isMax acc x),
          ← extOp_assoc isMax x acc x, extOp_comm isMax x acc, extOp_assoc isMax acc x x, extOp_idem isMax x]
    · exact foldl_extOp_idem_mem isMax xs x (extOp isMax acc a) hxs

private theorem foldl_extOp_filter_ne (isMax : Bool) (n : Int) :
    ∀ (l : List Int) (acc : Int), n ∈ l →
      extOp isMax n ((l.filter (fun x => !decide (x = n))).foldl (extOp isMax) acc) = l.foldl (extOp isMax) acc
  | [], _, h => nomatch h
  | a :: xs, acc, h => by
    simp only [List.filter_cons, List.foldl_cons]
    by_cases han : a = n
    · subst han
      simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hnx : a ∈ xs
      · rw [foldl_extOp_filter_ne isMax a xs acc hnx]
        rw [extOp_comm isMax acc a, foldl_extOp_shift isMax xs a acc, foldl_extOp_idem_mem isMax xs a acc hnx]
      · have hfilt : xs.filter (fun x => !decide (x = a)) = xs := by
          rw [List.filter_eq_self]
          intro y hy
          have hne : y ≠ a := fun heq => hnx (heq ▸ hy)
          simp only [hne, decide_false, Bool.not_false]
        rw [hfilt, ← foldl_extOp_shift isMax xs a acc, extOp_comm isMax a acc]
    · have hxs : n ∈ xs := by
        rcases List.mem_cons.mp h with rfl | ht
        · exact absurd rfl han
        · exact ht
      simp only [han, decide_false, Bool.not_false, ↓reduceIte, List.foldl_cons]
      exact foldl_extOp_filter_ne isMax n xs (extOp isMax acc a) hxs

private theorem length_filter_ne_lt {α : Type} [DecidableEq α] :
    ∀ {l : List α} {a : α}, a ∈ l → (l.filter (fun x => !decide (x = a))).length < l.length
  | [], _, h => nomatch h
  | x :: xs, a, h => by
    simp only [List.filter_cons, List.length_cons]
    by_cases hxa : x = a
    · subst hxa
      simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Nat.lt_succ_of_le (List.length_filter_le ..)
    · have hxs : a ∈ xs := by
        rcases List.mem_cons.mp h with rfl | ht
        · exact absurd rfl hxa
        · exact ht
      simp only [hxa, decide_false, Bool.not_false, ↓reduceIte, List.length_cons]
      exact Nat.succ_lt_succ (length_filter_ne_lt hxs)

theorem chooseFoldExtAux_eq_foldl (isMax : Bool) (intRank : Int → Nat) (base : Int) :
    ∀ (fuel : Nat) (l : List Int), l.length ≤ fuel →
      chooseFoldExtAux isMax intRank base fuel l = l.foldl (extOp isMax) base
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | fuel + 1, l, hlen => by
    unfold chooseFoldExtAux
    cases hm : chooseMinBy intRank l with
    | none =>
      have hnil := (chooseMinBy_eq_none intRank l).mp hm
      subst hnil; rfl
    | some n =>
      have hn : n ∈ l := chooseMinBy_mem intRank hm
      have hlt : (l.filter (fun x => !decide (x = n))).length < l.length := length_filter_ne_lt hn
      have ih := chooseFoldExtAux_eq_foldl isMax intRank base fuel (l.filter (fun x => !decide (x = n))) (by omega)
      simp only [ih]
      exact foldl_extOp_filter_ne isMax n l base hn

private theorem foldl_extOp_subset (isMax : Bool) :
    ∀ (l1 l2 : List Int) (base : Int), (∀ x, x ∈ l1 → x ∈ l2) →
      l1.foldl (extOp isMax) (l2.foldl (extOp isMax) base) = l2.foldl (extOp isMax) base
  | [], _, _, _ => rfl
  | x :: xs, l2, base, hsub => by
    simp only [List.foldl_cons]
    have hx : x ∈ l2 := hsub x (List.mem_cons_self ..)
    have hstep : extOp isMax (l2.foldl (extOp isMax) base) x = l2.foldl (extOp isMax) base := by
      rw [extOp_comm isMax]
      exact foldl_extOp_idem_mem isMax l2 x base hx
    rw [hstep]
    exact foldl_extOp_subset isMax xs l2 base (fun y hy => hsub y (List.mem_cons_of_mem x hy))

private theorem foldl_extOp_comm_lists (isMax : Bool) :
    ∀ (l1 l2 : List Int) (base : Int),
      l1.foldl (extOp isMax) (l2.foldl (extOp isMax) base) =
        l2.foldl (extOp isMax) (l1.foldl (extOp isMax) base)
  | [], _, _ => rfl
  | x :: xs, l2, base => by
    simp only [List.foldl_cons]
    rw [extOp_comm isMax (l2.foldl (extOp isMax) base) x,
        foldl_extOp_shift isMax xs x (l2.foldl (extOp isMax) base),
        foldl_extOp_comm_lists isMax xs l2 base,
        ← foldl_extOp_shift isMax l2 x (xs.foldl (extOp isMax) base),
        ← foldl_extOp_shift isMax xs x base,
        extOp_comm isMax x base]

theorem foldl_extOp_ext (isMax : Bool) (base : Int) {l1 l2 : List Int}
    (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.foldl (extOp isMax) base = l2.foldl (extOp isMax) base := by
  have h1 := foldl_extOp_subset isMax l1 l2 base (fun x hx => (heq x).mp hx)
  have h2 := foldl_extOp_subset isMax l2 l1 base (fun x hx => (heq x).mpr hx)
  rw [← h2, ← foldl_extOp_comm_lists isMax l1 l2 base, h1]

def _root_.TlxOptimization.ChooseSymPrelude.FinSet.chooseExtremum (isMax : Bool) (intRank : Int → Nat) (base : Int) (s : FinSet Int) : Int :=
  Quotient.liftOn s (fun l => chooseFoldExtAux isMax intRank base l.length l) (by
    intro l1 l2 h
    rw [chooseFoldExtAux_eq_foldl isMax intRank base l1.length l1 (Nat.le_refl _),
        chooseFoldExtAux_eq_foldl isMax intRank base l2.length l2 (Nat.le_refl _)]
    exact foldl_extOp_ext isMax base h)

-- Keyed-FD state model, message records, and multi-dimensional keyed maps.
abbrev Environment (K : Type) := Nat → K

def push {K : Type} (keys : Environment K) (k : K) : Environment K
  | 0 => k
  | i + 1 => keys i

def pushSub {K : Type} (subs : Nat → (K → Bool)) (s : K → Bool) : Nat → (K → Bool)
  | 0 => s
  | i + 1 => subs i

def renameKeys {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes)
    (keys : Environment (Key sizes)) : Environment (Key sizes) :=
  fun i => p.toFun (keys i)

theorem renameKeys_push {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes)
    (keys : Environment (Key sizes)) (k : Key sizes) :
    renameKeys p (push keys k) = push (renameKeys p keys) (p.toFun k) := by
  funext i; cases i <;> rfl

def renameSub {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes)
    (s : Key sizes → Bool) : Key sizes → Bool :=
  fun k => s (p.invFun k)

def renameSubs {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes)
    (subs : Nat → (Key sizes → Bool)) : Nat → (Key sizes → Bool) :=
  fun i => renameSub p (subs i)

theorem renameSubs_push {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes)
    (subs : Nat → (Key sizes → Bool)) (s : Key sizes → Bool) :
    renameSubs p (pushSub subs s) = pushSub (renameSubs p subs) (renameSub p s) := by
  funext i; cases i <;> rfl

abbrev FDKey {d : Nat} (sizes : Fin d → Nat) (D : Type) := List (Key sizes) × List D

def renameFDKey {d : Nat} {sizes : Fin d → Nat} {D : Type} (p : GroupPerm sizes)
    (k : FDKey sizes D) : FDKey sizes D :=
  (k.1.map p.toFun, k.2)

theorem renameFDKey_identity {d : Nat} {sizes : Fin d → Nat} {D : Type} (k : FDKey sizes D) :
    renameFDKey GroupPerm.identity k = k := by
  rcases k with ⟨ks, ds⟩
  simp only [renameFDKey, Prod.mk.injEq, and_true]
  induction ks with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | mk g i => simp only [List.map_cons, GroupPerm.toFun, GroupPerm.identity, Permutation.identity, id_eq, ih]

theorem renameFDKey_then {d : Nat} {sizes : Fin d → Nat} {D : Type} (p q : GroupPerm sizes) (k : FDKey sizes D) :
    renameFDKey (p.then q) k = renameFDKey q (renameFDKey p k) := by
  rcases k with ⟨ks, ds⟩
  simp only [renameFDKey, List.map_map, Prod.mk.injEq, and_true]
  apply List.map_congr_left
  intro a _; cases a; rfl

theorem renameFDKey_inverse {d : Nat} {sizes : Fin d → Nat} {D : Type} (p : GroupPerm sizes) (k : FDKey sizes D) :
    renameFDKey p.inverse (renameFDKey p k) = k := by
  rcases k with ⟨ks, ds⟩
  simp only [renameFDKey, List.map_map, Prod.mk.injEq, and_true]
  induction ks with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, Function.comp_apply, ih]
    congr 1
    cases a with
    | mk g i => simp only [GroupPerm.inverse, GroupPerm.toFun, Permutation.inverse, (p g).left]

theorem renameFDKey_right {d : Nat} {sizes : Fin d → Nat} {D : Type} (p : GroupPerm sizes) (k : FDKey sizes D) :
    renameFDKey p (renameFDKey p.inverse k) = k := by
  rcases k with ⟨ks, ds⟩
  simp only [renameFDKey, List.map_map, Prod.mk.injEq, and_true]
  induction ks with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, Function.comp_apply, ih]
    congr 1
    cases a with
    | mk g i => simp only [GroupPerm.inverse, GroupPerm.toFun, Permutation.inverse, (p g).right]

theorem renameFDKey_injective {d : Nat} {sizes : Fin d → Nat} {D : Type} (p : GroupPerm sizes)
    {k1 k2 : FDKey sizes D} : renameFDKey p k1 = renameFDKey p k2 ↔ k1 = k2 := by
  constructor
  · intro h
    have := congrArg (renameFDKey p.inverse) h
    simpa only [renameFDKey_inverse] using this
  · intro h; exact congrArg (renameFDKey p) h

structure MsgRec {d : Nat} (sizes : Fin d → Nat) (Meta D V : Type) where
  tag : Nat
  fdKey : FDKey sizes D
  extraKeys : List (Key sizes)
  meta_ : Meta
  val : V

def renameMsgRec {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type} (p : GroupPerm sizes)
    (r : MsgRec sizes Meta D V) : MsgRec sizes Meta D V where
  tag := r.tag
  fdKey := renameFDKey p r.fdKey
  extraKeys := r.extraKeys.map p.toFun
  meta_ := r.meta_
  val := r.val

theorem renameMsgRec_identity {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (r : MsgRec sizes Meta D V) : renameMsgRec GroupPerm.identity r = r := by
  rcases r with ⟨tag, fk, eks, m, v⟩
  simp only [renameMsgRec, renameFDKey_identity, MsgRec.mk.injEq, true_and, and_true]
  induction eks with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | mk g i => simp only [List.map_cons, GroupPerm.toFun, GroupPerm.identity, Permutation.identity, id_eq, ih]

theorem renameMsgRec_then {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type} (p q : GroupPerm sizes)
    (r : MsgRec sizes Meta D V) : renameMsgRec (p.then q) r = renameMsgRec q (renameMsgRec p r) := by
  rcases r with ⟨tag, fk, eks, m, v⟩
  simp only [renameMsgRec, renameFDKey_then, List.map_map, MsgRec.mk.injEq, true_and, and_true]
  apply List.map_congr_left
  intro a _; cases a; rfl

theorem renameMsgRec_inverse {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type} (p : GroupPerm sizes)
    (r : MsgRec sizes Meta D V) : renameMsgRec p.inverse (renameMsgRec p r) = r := by
  rcases r with ⟨tag, fk, eks, m, v⟩
  simp only [renameMsgRec, renameFDKey_inverse, List.map_map, MsgRec.mk.injEq, true_and, and_true]
  induction eks with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, Function.comp_apply, ih]
    congr 1
    cases a with
    | mk g i => simp only [GroupPerm.inverse, GroupPerm.toFun, Permutation.inverse, (p g).left]

theorem renameMsgRec_right {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type} (p : GroupPerm sizes)
    (r : MsgRec sizes Meta D V) : renameMsgRec p (renameMsgRec p.inverse r) = r := by
  rcases r with ⟨tag, fk, eks, m, v⟩
  simp only [renameMsgRec, renameFDKey_right, List.map_map, MsgRec.mk.injEq, true_and, and_true]
  induction eks with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, Function.comp_apply, ih]
    congr 1
    cases a with
    | mk g i => simp only [GroupPerm.inverse, GroupPerm.toFun, Permutation.inverse, (p g).right]

structure MapEntry (Meta D V : Type) where
  trackedData : List D
  trackedVal : V
  extraMeta : Meta

structure FDState (C M MS : Type) {d : Nat} (sizes : Fin d → Nat) (Meta D V : Type) where
  core : C
  maps : M → List (Key sizes) → MapEntry Meta D V
  msgs : MS → FinSet (MsgRec sizes Meta D V)

def renameFDState {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (p : GroupPerm sizes) (st : FDState C M MS sizes Meta D V) : FDState C M MS sizes Meta D V where
  core := st.core
  maps := fun m ks => st.maps m (ks.map p.invFun)
  msgs := fun ms => (st.msgs ms).map (renameMsgRec p)

@[simp] theorem renameFDState_core {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (p : GroupPerm sizes) (st : FDState C M MS sizes Meta D V) :
    (renameFDState p st).core = st.core := rfl

theorem map_inv_toFun {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) (ks : List (Key sizes)) :
    (ks.map p.toFun).map p.invFun = ks := by
  induction ks with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, p.left, ih]

theorem map_toFun_inv {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) (ks : List (Key sizes)) :
    (ks.map p.invFun).map p.toFun = ks := by
  induction ks with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, p.right, ih]

theorem renameFDState_identity {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (st : FDState C M MS sizes Meta D V) : renameFDState GroupPerm.identity st = st := by
  rcases st with ⟨c, mp, ms⟩
  simp only [renameFDState, FDState.mk.injEq, true_and]
  constructor
  · funext m ks
    congr 1
    induction ks with
    | nil => rfl
    | cons a t ih =>
      cases a with
      | mk g i => simp only [List.map_cons, GroupPerm.invFun, GroupPerm.identity, Permutation.identity, id_eq, ih]
  · funext msId
    have hfun : (renameMsgRec (sizes := sizes) (Meta := Meta) (D := D) (V := V) GroupPerm.identity) = id :=
      funext renameMsgRec_identity
    rw [hfun, FinSet.map_id]

theorem renameFDState_then {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (p q : GroupPerm sizes) (st : FDState C M MS sizes Meta D V) :
    renameFDState (p.then q) st = renameFDState q (renameFDState p st) := by
  rcases st with ⟨c, mp, ms⟩
  simp only [renameFDState, FDState.mk.injEq, true_and]
  constructor
  · funext m ks
    congr 1
    simp only [List.map_map]
    apply List.map_congr_left
    intro a _; cases a; rfl
  · funext id
    rw [FinSet.map_comp]
    congr 1
    funext r
    exact renameMsgRec_then p q r

theorem renameFDState_inverse {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (p : GroupPerm sizes) (st : FDState C M MS sizes Meta D V) :
    renameFDState p.inverse (renameFDState p st) = st := by
  rcases st with ⟨c, mp, ms⟩
  simp only [renameFDState, FDState.mk.injEq, true_and]
  constructor
  · funext m ks
    congr 1
    simp only [List.map_map]
    induction ks with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, Function.comp_apply, ih]
      congr 1
      cases a with
      | mk g i => simp only [GroupPerm.inverse, GroupPerm.invFun, Permutation.inverse, (p g).left]
  · funext msId
    rw [FinSet.map_comp]
    have hfun : (fun r : MsgRec sizes Meta D V => renameMsgRec p.inverse (renameMsgRec p r)) = id :=
      funext (renameMsgRec_inverse p)
    rw [hfun, FinSet.map_id]

-- Evaluation environments and syntax.
structure FDEnv {d : Nat} (sizes : Fin d → Nat) (Meta D V : Type) where
  keys : Environment (Key sizes)
  subsets : Nat → (Key sizes → Bool)
  msgs : List (MsgRec sizes Meta D V)
  datas : List D
  vals : List V

def renameFDEnv {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type} (p : GroupPerm sizes)
    (env : FDEnv sizes Meta D V) : FDEnv sizes Meta D V where
  keys := renameKeys p env.keys
  subsets := renameSubs p env.subsets
  msgs := env.msgs.map (renameMsgRec p)
  datas := env.datas
  vals := env.vals

inductive FDKeyRef where
  | bound (idx : Nat)
  | msgFDKey (msgIdx : Nat) (coordIdx : Nat)
  | msgExtraKey (msgIdx : Nat) (coordIdx : Nat)
  deriving DecidableEq

-- Note: returning `Option (Key sizes)` avoids any default-key equivariance side condition.
def evalFDKeyRefOpt {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (env : FDEnv sizes Meta D V) : FDKeyRef → Option (Key sizes)
  | .bound i => some (env.keys i)
  | .msgFDKey mi ci => (env.msgs[mi]?).bind (fun r => r.fdKey.1[ci]?)
  | .msgExtraKey mi ci => (env.msgs[mi]?).bind (fun r => r.extraKeys[ci]?)

theorem evalFDKeyRefOpt_rename {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (p : GroupPerm sizes) (env : FDEnv sizes Meta D V) (kr : FDKeyRef) :
    evalFDKeyRefOpt (renameFDEnv p env) kr = (evalFDKeyRefOpt env kr).map p.toFun := by
  cases kr with
  | bound i => rfl
  | msgFDKey mi ci =>
    simp only [evalFDKeyRefOpt, renameFDEnv, List.getElem?_map]
    cases env.msgs[mi]? with
    | none => rfl
    | some r => simp only [Option.map_some, Option.bind_some, renameMsgRec, renameFDKey, List.getElem?_map]
  | msgExtraKey mi ci =>
    simp only [evalFDKeyRefOpt, renameFDEnv, List.getElem?_map]
    cases env.msgs[mi]? with
    | none => rfl
    | some r => simp only [Option.map_some, Option.bind_some, renameMsgRec, List.getElem?_map]

def evalKeyListOpt {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (env : FDEnv sizes Meta D V) : List FDKeyRef → Option (List (Key sizes))
  | [] => some []
  | kr :: rest =>
    match evalFDKeyRefOpt env kr, evalKeyListOpt env rest with
    | some k, some ks => some (k :: ks)
    | _, _ => none

theorem evalKeyListOpt_rename {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (p : GroupPerm sizes) (env : FDEnv sizes Meta D V) :
    ∀ krs : List FDKeyRef, evalKeyListOpt (renameFDEnv p env) krs = (evalKeyListOpt env krs).map (List.map p.toFun)
  | [] => rfl
  | kr :: rest => by
    simp only [evalKeyListOpt, evalFDKeyRefOpt_rename, evalKeyListOpt_rename p env rest]
    cases evalFDKeyRefOpt env kr <;> cases evalKeyListOpt env rest <;> rfl

theorem evalKeyListOpt_env_eq {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    {env0 env1 : FDEnv sizes Meta D V}
    (hk : env1.keys = env0.keys) (hm : env1.msgs = env0.msgs) :
    ∀ krs, evalKeyListOpt env1 krs = evalKeyListOpt env0 krs
  | [] => rfl
  | kr :: rest => by
    have h1 : evalFDKeyRefOpt env1 kr = evalFDKeyRefOpt env0 kr := by
      cases kr <;> simp only [evalFDKeyRefOpt, hk, hm]
    simp only [evalKeyListOpt, h1, evalKeyListOpt_env_eq hk hm rest]

structure FDLeafSpec (M : Type) where
  id : Nat
  mapReads : List (M × List FDKeyRef)
  deriving DecidableEq

structure FDLeafArgs (Meta D V : Type) where
  mapVals : List (Option (MapEntry Meta D V))
  msgTags : List Nat
  msgDatas : List (List D)
  msgMetas : List Meta
  msgVals : List V
  datas : List D
  vals : List V

def evalFDLeafSpec {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V) (spec : FDLeafSpec M) :
    FDLeafArgs Meta D V where
  mapVals := spec.mapReads.map (fun item => (evalKeyListOpt env item.2).map (st.maps item.1))
  msgTags := env.msgs.map (·.tag)
  msgDatas := env.msgs.map (·.fdKey.2)
  msgMetas := env.msgs.map (·.meta_)
  msgVals := env.msgs.map (·.val)
  datas := env.datas
  vals := env.vals

theorem evalFDLeafSpec_rename {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (p : GroupPerm sizes) (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V) (spec : FDLeafSpec M) :
    evalFDLeafSpec (renameFDState p st) (renameFDEnv p env) spec = evalFDLeafSpec st env spec := by
  simp only [evalFDLeafSpec, renameFDState, FDLeafArgs.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · apply List.map_congr_left
    intro item _
    rw [evalKeyListOpt_rename]
    cases evalKeyListOpt env item.2 with
    | none => rfl
    | some ks => simp only [Option.map_some, map_inv_toFun]
  · simp only [renameFDEnv, List.map_map]; rfl
  · simp only [renameFDEnv, List.map_map]; rfl
  · simp only [renameFDEnv, List.map_map]; rfl
  · simp only [renameFDEnv, List.map_map]; rfl

inductive FDDataRef (M : Type) where
  | constData (cid : Nat)
  | localData (idx : Nat)
  | msgFDData (msgIdx : Nat) (coordIdx : Nat)
  | mapTrackedData (mapId : M) (keyRefs : List FDKeyRef) (coordIdx : Nat)
  | leaf (spec : FDLeafSpec M)
  deriving DecidableEq

def evalFDDataRef {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (defaultData : D)
    (dataFn : Nat → FDLeafArgs Meta D V → D)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V) : FDDataRef M → D
  | .constData cid => constData cid
  | .localData idx => env.datas[idx]?.getD defaultData
  | .msgFDData mi ci => ((env.msgs[mi]?).bind (fun r => r.fdKey.2[ci]?)).getD defaultData
  | .mapTrackedData mid krs ci =>
      ((evalKeyListOpt env krs).bind (fun ks => (st.maps mid ks).trackedData[ci]?)).getD defaultData
  | .leaf spec => dataFn spec.id (evalFDLeafSpec st env spec)

theorem evalFDDataRef_rename {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (p : GroupPerm sizes) (constData : Nat → D) (defaultData : D)
    (dataFn : Nat → FDLeafArgs Meta D V → D)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V) (dr : FDDataRef M) :
    evalFDDataRef constData defaultData dataFn (renameFDState p st) (renameFDEnv p env) dr =
      evalFDDataRef constData defaultData dataFn st env dr := by
  cases dr with
  | constData _ => rfl
  | localData _ => rfl
  | msgFDData mi ci =>
    simp only [evalFDDataRef, renameFDEnv, List.getElem?_map]
    cases env.msgs[mi]? <;> rfl
  | mapTrackedData mid krs ci =>
    simp only [evalFDDataRef, renameFDState, evalKeyListOpt_rename]
    cases evalKeyListOpt env krs with
    | none => rfl
    | some ks => simp only [Option.map_some, Option.bind_some, map_inv_toFun]
  | leaf spec => simp only [evalFDDataRef, evalFDLeafSpec_rename]

structure FDKeySpec (M : Type) where
  symKeys : List FDKeyRef
  dataKeys : List (FDDataRef M)
  deriving DecidableEq

def evalFDKeySpecOpt {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (defaultData : D)
    (dataFn : Nat → FDLeafArgs Meta D V → D)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V) (ks : FDKeySpec M) :
    Option (FDKey sizes D) :=
  (evalKeyListOpt env ks.symKeys).map (fun sks =>
    (sks, ks.dataKeys.map (evalFDDataRef constData defaultData dataFn st env)))

theorem evalFDKeySpecOpt_rename {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (p : GroupPerm sizes) (constData : Nat → D) (defaultData : D)
    (dataFn : Nat → FDLeafArgs Meta D V → D)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V) (ks : FDKeySpec M) :
    evalFDKeySpecOpt constData defaultData dataFn (renameFDState p st) (renameFDEnv p env) ks =
      (evalFDKeySpecOpt constData defaultData dataFn st env ks).map (renameFDKey p) := by
  unfold evalFDKeySpecOpt
  rw [evalKeyListOpt_rename]
  have hd : ks.dataKeys.map (evalFDDataRef constData defaultData dataFn (renameFDState p st) (renameFDEnv p env)) =
      ks.dataKeys.map (evalFDDataRef constData defaultData dataFn st env) := by
    apply List.map_congr_left
    intro dr _
    exact evalFDDataRef_rename p constData defaultData dataFn st env dr
  rw [hd]
  cases evalKeyListOpt env ks.symKeys <;> rfl

-- Pure tests (choice-free, total).
inductive FDPureTest (d : Nat) (M MS : Type) where
  | truth (b : Bool)
  | leaf (spec : FDLeafSpec M)
  | keyEq (a b : FDKeyRef)
  | inGroup (k : FDKeyRef) (mask : GroupMask d)
  | inSubset (k : FDKeyRef) (subIdx : Nat)
  | msgTagEq (msgIdx : Nat) (tag : Nat)
  | dataEqConst (dr : FDDataRef M) (cid : Nat)
  | dataNeqConst (dr : FDDataRef M) (cid : Nat)
  | mapEqConst (mapId : M) (keyRefs : List FDKeyRef) (constValId : Nat)
  | msgKeyAbsent (ms : MS) (tag : Nat) (keySpec : FDKeySpec M)
  | msgKeyAgree (ms : MS) (tag : Nat) (keySpec : FDKeySpec M) (valSpec : FDLeafSpec M)
  | conj (a b : FDPureTest d M MS)
  | disj (a b : FDPureTest d M MS)
  | neg (a : FDPureTest d M MS)
  | all (mask : GroupMask d) (body : FDPureTest d M MS)
  | existsKey (mask : GroupMask d) (body : FDPureTest d M MS)
  | allSubset (subIdx : Nat) (mask : GroupMask d) (body : FDPureTest d M MS)
  | someSubset (subIdx : Nat) (mask : GroupMask d) (body : FDPureTest d M MS)
  | someKSubset (mask : GroupMask d) (card : Nat) (body : FDPureTest d M MS)
  | msgAll (ms : MS) (body : FDPureTest d M MS)
  | msgSome (ms : MS) (body : FDPureTest d M MS)
  | bindData (dr : FDDataRef M) (body : FDPureTest d M MS)
  | bindMsgExtremum (isMax : Bool) (ms : MS) (baseDataId : Nat)
      (filter : FDPureTest d M MS) (projCoord : Nat) (body : FDPureTest d M MS)

def FDPureTest.eval {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool)
    (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V)
    (env : FDEnv sizes Meta D V) : FDPureTest d M MS → Bool := by
  classical
  exact fun t => match t with
    | .truth b => b
    | .leaf spec => testFn spec.id (evalFDLeafSpec st env spec)
    | .keyEq a b => decide (evalFDKeyRefOpt env a = evalFDKeyRefOpt env b)
    | .inGroup k mask =>
        match evalFDKeyRefOpt env k with
        | some key => mask key.1
        | none => false
    | .inSubset k subIdx =>
        match evalFDKeyRefOpt env k with
        | some key => env.subsets subIdx key
        | none => false
    | .msgTagEq mi tag =>
        match env.msgs[mi]? with
        | some r => decide (r.tag = tag)
        | none => false
    | .dataEqConst dr cid =>
        decide (evalFDDataRef constData defaultData dataFn st env dr = constData cid)
    | .dataNeqConst dr cid =>
        decide (evalFDDataRef constData defaultData dataFn st env dr ≠ constData cid)
    | .mapEqConst mid krs cid =>
        match evalKeyListOpt env krs with
        | some ks => decide ((st.maps mid ks).trackedVal = constVal cid)
        | none => false
    | .msgKeyAbsent ms tag keySpec =>
        match evalFDKeySpecOpt constData defaultData dataFn st env keySpec with
        | some fk => (st.msgs ms).all (fun r => !(decide (r.tag = tag) && decide (r.fdKey = fk)))
        | none => false
    | .msgKeyAgree ms tag keySpec valSpec =>
        match evalFDKeySpecOpt constData defaultData dataFn st env keySpec with
        | some fk =>
            let targetV := valFn valSpec.id (evalFDLeafSpec st env valSpec)
            (st.msgs ms).all (fun r => !(decide (r.tag = tag) && decide (r.fdKey = fk)) || decide (r.val = targetV))
        | none => false
    | .conj a b =>
        a.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env &&
        b.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env
    | .disj a b =>
        a.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env ||
        b.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env
    | .neg a => !(a.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env)
    | .all mask body =>
        (allKeys sizes).all (fun k => !(mask k.1) ||
          body.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st
            { env with keys := push env.keys k })
    | .existsKey mask body =>
        (allKeys sizes).any (fun k => mask k.1 &&
          body.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st
            { env with keys := push env.keys k })
    | .allSubset subIdx mask body =>
        (allKeys sizes).all (fun k => !(mask k.1 && env.subsets subIdx k) ||
          body.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st
            { env with keys := push env.keys k })
    | .someSubset subIdx mask body =>
        (allKeys sizes).any (fun k => mask k.1 && env.subsets subIdx k &&
          body.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st
            { env with keys := push env.keys k })
    | .someKSubset mask card body =>
        decide (∃ sub : Key sizes → Bool,
          (∀ k, sub k = true → mask k.1 = true) ∧ countKeys sizes mask sub = card ∧
          body.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st
            { env with subsets := pushSub env.subsets sub } = true)
    | .msgAll ms body =>
        (st.msgs ms).all (fun r =>
          body.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st
            { env with msgs := r :: env.msgs })
    | .msgSome ms body =>
        (st.msgs ms).any (fun r =>
          body.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st
            { env with msgs := r :: env.msgs })
    | .bindData dr body =>
        let dval := evalFDDataRef constData defaultData dataFn st env dr
        body.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st
          { env with datas := dval :: env.datas }
    | .bindMsgExtremum isMax ms baseDataId filter projCoord body =>
        let filtered := (st.msgs ms).filter (fun r =>
          filter.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st
            { env with msgs := r :: env.msgs })
        let ints := filtered.map (fun r => dataToInt (r.fdKey.2[projCoord]?.getD defaultData))
        let z := ints.chooseExtremum isMax intRank (dataToInt (constData baseDataId))
        body.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st
          { env with datas := intToData z :: env.datas }

private theorem allKeys_all_rename {d : Nat} {sizes : Fin d → Nat}
    (p : GroupPerm sizes) (f f' : Key sizes → Bool)
    (heq : ∀ k, f' k = f (p.invFun k)) :
    (allKeys sizes).all f' = (allKeys sizes).all f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro h k _
    have hp := h (p.toFun k) (mem_allKeys _)
    rwa [heq, p.left] at hp
  · intro h k _
    rw [heq]; exact h (p.invFun k) (mem_allKeys _)

private theorem allKeys_any_rename {d : Nat} {sizes : Fin d → Nat}
    (p : GroupPerm sizes) (f f' : Key sizes → Bool)
    (heq : ∀ k, f' k = f (p.invFun k)) :
    (allKeys sizes).any f' = (allKeys sizes).any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk⟩
    rw [heq] at hk; exact ⟨p.invFun k, mem_allKeys _, hk⟩
  · rintro ⟨k, _, hk⟩
    refine ⟨p.toFun k, mem_allKeys _, ?_⟩
    rwa [heq, p.left]

theorem FDPureTest.equivariant {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (p : GroupPerm sizes)
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool)
    (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V)
    (t : FDPureTest d M MS) (env : FDEnv sizes Meta D V) :
    t.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn (renameFDState p st) (renameFDEnv p env) =
      t.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env := by
  classical
  induction t generalizing env with
  | truth _ => rfl
  | leaf spec => simp only [FDPureTest.eval, evalFDLeafSpec_rename]
  | keyEq a b =>
    simp only [FDPureTest.eval, evalFDKeyRefOpt_rename]
    apply decide_eq_decide.mpr
    cases evalFDKeyRefOpt env a <;> cases evalFDKeyRefOpt env b <;>
      simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq, p.injective]
  | inGroup k mask =>
    simp only [FDPureTest.eval, evalFDKeyRefOpt_rename]
    cases evalFDKeyRefOpt env k <;> rfl
  | inSubset k subIdx =>
    simp only [FDPureTest.eval, evalFDKeyRefOpt_rename]
    cases evalFDKeyRefOpt env k with
    | none => rfl
    | some key => simp only [Option.map_some, renameFDEnv, renameSubs, renameSub, p.left]
  | msgTagEq mi tag =>
    simp only [FDPureTest.eval, renameFDEnv, List.getElem?_map]
    cases env.msgs[mi]? <;> rfl
  | dataEqConst dr cid => simp only [FDPureTest.eval, evalFDDataRef_rename]
  | dataNeqConst dr cid => simp only [FDPureTest.eval, evalFDDataRef_rename]
  | mapEqConst mid krs cid =>
    simp only [FDPureTest.eval, renameFDState, evalKeyListOpt_rename]
    cases evalKeyListOpt env krs with
    | none => rfl
    | some ks => simp only [Option.map_some, map_inv_toFun]
  | msgKeyAbsent ms tag keySpec =>
    simp only [FDPureTest.eval, evalFDKeySpecOpt_rename]
    cases evalFDKeySpecOpt constData defaultData dataFn st env keySpec with
    | none => rfl
    | some fk =>
      simp only [Option.map_some, renameFDState]
      apply Bool.eq_iff_iff.mpr
      simp only [FinSet.all_eq_true, FinSet.mem_map]
      constructor
      · intro h r hr
        have hp := h (renameMsgRec p r) ⟨r, hr, rfl⟩
        by_cases h1 : r.tag = tag <;> by_cases h2 : r.fdKey = fk <;>
          simp_all [renameMsgRec, renameFDKey_injective]
      · intro h r' hr'
        rcases hr' with ⟨r, hr, rfl⟩
        have hp := h r hr
        by_cases h1 : r.tag = tag <;> by_cases h2 : r.fdKey = fk <;>
          simp_all [renameMsgRec, renameFDKey_injective]
  | msgKeyAgree ms tag keySpec valSpec =>
    simp only [FDPureTest.eval, evalFDKeySpecOpt_rename, evalFDLeafSpec_rename]
    cases evalFDKeySpecOpt constData defaultData dataFn st env keySpec with
    | none => rfl
    | some fk =>
      simp only [Option.map_some, renameFDState]
      apply Bool.eq_iff_iff.mpr
      simp only [FinSet.all_eq_true, FinSet.mem_map]
      constructor
      · intro h r hr
        have hp := h (renameMsgRec p r) ⟨r, hr, rfl⟩
        by_cases h1 : r.tag = tag <;> by_cases h2 : r.fdKey = fk <;>
          by_cases h3 : r.val = valFn valSpec.id (evalFDLeafSpec st env valSpec) <;>
          simp_all [renameMsgRec, renameFDKey_injective]
      · intro h r' hr'
        rcases hr' with ⟨r, hr, rfl⟩
        have hp := h r hr
        by_cases h1 : r.tag = tag <;> by_cases h2 : r.fdKey = fk <;>
          by_cases h3 : r.val = valFn valSpec.id (evalFDLeafSpec st env valSpec) <;>
          simp_all [renameMsgRec, renameFDKey_injective]
  | conj a b iha ihb => simp only [FDPureTest.eval, iha, ihb]
  | disj a b iha ihb => simp only [FDPureTest.eval, iha, ihb]
  | neg a iha => simp only [FDPureTest.eval, iha]
  | all mask body ih =>
    simp only [FDPureTest.eval]
    apply allKeys_all_rename p
    intro k
    have hp := ih { env with keys := push env.keys (p.invFun k) }
    have hren : renameFDEnv p { env with keys := push env.keys (p.invFun k) } =
        { renameFDEnv p env with keys := push (renameFDEnv p env).keys k } := by
      simp only [renameFDEnv, renameKeys_push, p.right]
    rw [hren] at hp
    simp only [GroupPerm.invFun_fst, hp]
  | existsKey mask body ih =>
    simp only [FDPureTest.eval]
    apply allKeys_any_rename p
    intro k
    have hp := ih { env with keys := push env.keys (p.invFun k) }
    have hren : renameFDEnv p { env with keys := push env.keys (p.invFun k) } =
        { renameFDEnv p env with keys := push (renameFDEnv p env).keys k } := by
      simp only [renameFDEnv, renameKeys_push, p.right]
    rw [hren] at hp
    simp only [GroupPerm.invFun_fst, hp]
  | allSubset subIdx mask body ih =>
    simp only [FDPureTest.eval]
    apply allKeys_all_rename p
    intro k
    have hp := ih { env with keys := push env.keys (p.invFun k) }
    have hren : renameFDEnv p { env with keys := push env.keys (p.invFun k) } =
        { renameFDEnv p env with keys := push (renameFDEnv p env).keys k } := by
      simp only [renameFDEnv, renameKeys_push, p.right]
    rw [hren] at hp
    rw [hp]
    simp only [GroupPerm.invFun_fst, renameFDEnv, renameSubs, renameSub]
  | someSubset subIdx mask body ih =>
    simp only [FDPureTest.eval]
    apply allKeys_any_rename p
    intro k
    have hp := ih { env with keys := push env.keys (p.invFun k) }
    have hren : renameFDEnv p { env with keys := push env.keys (p.invFun k) } =
        { renameFDEnv p env with keys := push (renameFDEnv p env).keys k } := by
      simp only [renameFDEnv, renameKeys_push, p.right]
    rw [hren] at hp
    rw [hp]
    simp only [GroupPerm.invFun_fst, renameFDEnv, renameSubs, renameSub]
  | someKSubset mask card body ih =>
    simp only [FDPureTest.eval]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨sub', hmask', hcard', hbody'⟩
      let sub : Key sizes → Bool := fun k => sub' (p.toFun k)
      have hsub_ren : renameSub p sub = sub' := by funext k; simp only [renameSub, sub, p.right]
      have hmask : ∀ k, sub k = true → mask k.1 = true := fun k hk => hmask' (p.toFun k) hk
      have hcard : countKeys sizes mask sub = card := by
        have hc : countKeys sizes mask (renameSub p sub) = countKeys sizes mask sub := countKeys_rename p mask sub
        rw [hsub_ren] at hc
        exact hc.symm.trans hcard'
      have hp := ih { env with subsets := pushSub env.subsets sub }
      have hren : renameFDEnv p { env with subsets := pushSub env.subsets sub } =
          { renameFDEnv p env with subsets := pushSub (renameFDEnv p env).subsets sub' } := by
        simp only [renameFDEnv, renameSubs_push, hsub_ren]
      rw [hren] at hp
      exact ⟨sub, hmask, hcard, hp.symm.trans hbody'⟩
    · rintro ⟨sub, hmask, hcard, hbody⟩
      let sub' := renameSub p sub
      have hmask' : ∀ k, sub' k = true → mask k.1 = true := fun k hk => hmask (p.invFun k) hk
      have hcard' : countKeys sizes mask sub' = card := (countKeys_rename p mask sub).trans hcard
      have hp := ih { env with subsets := pushSub env.subsets sub }
      have hren : renameFDEnv p { env with subsets := pushSub env.subsets sub } =
          { renameFDEnv p env with subsets := pushSub (renameFDEnv p env).subsets sub' } := by
        simp only [renameFDEnv, renameSubs_push, sub']
      rw [hren] at hp
      exact ⟨sub', hmask', hcard', hp.trans hbody⟩
  | msgAll ms body ih =>
    simp only [FDPureTest.eval]
    apply Bool.eq_iff_iff.mpr
    simp only [renameFDState, FinSet.all_eq_true, FinSet.mem_map]
    constructor
    · intro h r hr
      have hp := ih { env with msgs := r :: env.msgs }
      have hren : renameFDEnv p { env with msgs := r :: env.msgs } =
          { renameFDEnv p env with msgs := renameMsgRec p r :: (renameFDEnv p env).msgs } := rfl
      rw [hren] at hp
      exact hp.symm.trans (h (renameMsgRec p r) ⟨r, hr, rfl⟩)
    · intro h r' hr'
      rcases hr' with ⟨r, hr, rfl⟩
      have hp := ih { env with msgs := r :: env.msgs }
      have hren : renameFDEnv p { env with msgs := r :: env.msgs } =
          { renameFDEnv p env with msgs := renameMsgRec p r :: (renameFDEnv p env).msgs } := rfl
      rw [hren] at hp
      exact hp.trans (h r hr)
  | msgSome ms body ih =>
    simp only [FDPureTest.eval]
    apply Bool.eq_iff_iff.mpr
    simp only [renameFDState, FinSet.any_eq_true, FinSet.mem_map]
    constructor
    · rintro ⟨r', ⟨r, hr, rfl⟩, hb⟩
      have hp := ih { env with msgs := r :: env.msgs }
      have hren : renameFDEnv p { env with msgs := r :: env.msgs } =
          { renameFDEnv p env with msgs := renameMsgRec p r :: (renameFDEnv p env).msgs } := rfl
      rw [hren] at hp
      exact ⟨r, hr, hp.symm.trans hb⟩
    · rintro ⟨r, hr, hb⟩
      have hp := ih { env with msgs := r :: env.msgs }
      have hren : renameFDEnv p { env with msgs := r :: env.msgs } =
          { renameFDEnv p env with msgs := renameMsgRec p r :: (renameFDEnv p env).msgs } := rfl
      rw [hren] at hp
      exact ⟨renameMsgRec p r, ⟨r, hr, rfl⟩, hp.trans hb⟩
  | bindData dr body ih =>
    simp only [FDPureTest.eval, evalFDDataRef_rename]
    exact ih { env with datas := evalFDDataRef constData defaultData dataFn st env dr :: env.datas }
  | bindMsgExtremum isMax ms baseDataId filter projCoord body ihf ihb =>
    simp only [FDPureTest.eval]
    have hints :
        (((renameFDState p st).msgs ms).filter (fun r =>
          filter.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn
            (renameFDState p st) { renameFDEnv p env with msgs := r :: (renameFDEnv p env).msgs })).map
            (fun r => dataToInt (r.fdKey.2[projCoord]?.getD defaultData)) =
        ((st.msgs ms).filter (fun r =>
          filter.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn
            st { env with msgs := r :: env.msgs })).map
            (fun r => dataToInt (r.fdKey.2[projCoord]?.getD defaultData)) := by
      apply FinSet.ext
      intro z
      simp only [renameFDState, FinSet.mem_map, FinSet.mem_filter]
      constructor
      · rintro ⟨r', ⟨⟨r, hr, rfl⟩, hf'⟩, rfl⟩
        have hp := ihf { env with msgs := r :: env.msgs }
        have hren : renameFDEnv p { env with msgs := r :: env.msgs } =
            { renameFDEnv p env with msgs := renameMsgRec p r :: (renameFDEnv p env).msgs } := rfl
        rw [hren] at hp
        exact ⟨r, ⟨hr, hp.symm.trans hf'⟩, rfl⟩
      · rintro ⟨r, ⟨hr, hf⟩, rfl⟩
        have hp := ihf { env with msgs := r :: env.msgs }
        have hren : renameFDEnv p { env with msgs := r :: env.msgs } =
            { renameFDEnv p env with msgs := renameMsgRec p r :: (renameFDEnv p env).msgs } := rfl
        rw [hren] at hp
        exact ⟨renameMsgRec p r, ⟨⟨r, hr, rfl⟩, hp.trans hf⟩, rfl⟩
    rw [hints]
    exact ihb { env with datas := intToData (FinSet.chooseExtremum isMax intRank (dataToInt (constData baseDataId))
      (((st.msgs ms).filter (fun r =>
        filter.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn
          st { env with msgs := r :: env.msgs })).map
        (fun r => dataToInt (r.fdKey.2[projCoord]?.getD defaultData)))) :: env.datas }

-- Inductive keyed functional-dependency invariants.
abbrev ActiveGuard := Option (Nat × Nat)

def isActive {D : Type} (constData : Nat → D) (active : ActiveGuard) (ds : List D) : Prop :=
  match active with
  | none => True
  | some (coord, sentCid) => ∃ d, ds[coord]? = some d ∧ d ≠ constData sentCid

structure OneShotSpec (M MS : Type) where
  mapId : M
  freshValId : Nat
  ms : MS
  srcTag : Nat
  fixedDataIds : List Nat
  deriving DecidableEq

structure SourceFDSpec (MS : Type) where
  ms : MS
  srcTag : Nat
  symArity : Nat
  active : ActiveGuard
  deriving DecidableEq

structure ProvMapSpec (M MS : Type) where
  mapId : M
  symKeyCoords : List Nat
  ms : MS
  srcTag : Nat
  active : ActiveGuard
  deriving DecidableEq

structure DerivedTagSpec (MS : Type) where
  ms : MS
  dstTag : Nat
  srcTag : Nat
  active : ActiveGuard
  deriving DecidableEq

structure FDInvSpec (M MS : Type) where
  oneShots : List (OneShotSpec M MS)
  sources : List (SourceFDSpec MS)
  provMaps : List (ProvMapSpec M MS)
  derived : List (DerivedTagSpec MS)

def pickCoords {α : Type} : List Nat → List α → Option (List α)
  | [], _ => some []
  | i :: rest, xs =>
      match xs[i]?, pickCoords rest xs with
      | some a, some bs => some (a :: bs)
      | _, _ => none

theorem pickCoords_map {α β : Type} (f : α → β) :
    ∀ (coords : List Nat) (xs : List α),
      pickCoords coords (xs.map f) = (pickCoords coords xs).map (List.map f)
  | [], _ => rfl
  | i :: rest, xs => by
    simp only [pickCoords, List.getElem?_map, pickCoords_map f rest xs]
    cases xs[i]? <;> cases pickCoords rest xs <;> rfl

def oneShotHolds {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (constVal : Nat → V) (os : OneShotSpec M MS)
    (st : FDState C M MS sizes Meta D V) : Prop :=
  ∀ ks : List (Key sizes),
    (st.maps os.mapId ks).trackedVal = constVal os.freshValId →
    ∀ r, r ∈ st.msgs os.ms → r.tag = os.srcTag → r.fdKey ≠ (ks, os.fixedDataIds.map constData)

def msgKeyedUniformVal {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (ms : MS) (tag : Nat) (active : ActiveGuard)
    (st : FDState C M MS sizes Meta D V) : Prop :=
  ∀ r1 r2, r1 ∈ st.msgs ms → r2 ∈ st.msgs ms →
    r1.tag = tag → r2.tag = tag →
    isActive constData active r1.fdKey.2 →
    r1.fdKey = r2.fdKey → r1.val = r2.val

def provMapHolds {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (pm : ProvMapSpec M MS)
    (st : FDState C M MS sizes Meta D V) : Prop :=
  ∀ ks : List (Key sizes), ∀ sks : List (Key sizes),
    pickCoords pm.symKeyCoords ks = some sks →
    isActive constData pm.active (st.maps pm.mapId ks).trackedData →
    ∃ r, r ∈ st.msgs pm.ms ∧ r.tag = pm.srcTag ∧
      r.fdKey = (sks, (st.maps pm.mapId ks).trackedData) ∧
      r.val = (st.maps pm.mapId ks).trackedVal

def derivedTagHolds {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (dt : DerivedTagSpec MS)
    (st : FDState C M MS sizes Meta D V) : Prop :=
  ∀ r, r ∈ st.msgs dt.ms → r.tag = dt.dstTag → isActive constData dt.active r.fdKey.2 →
    ∃ r0, r0 ∈ st.msgs dt.ms ∧ r0.tag = dt.srcTag ∧ r0.fdKey = r.fdKey ∧ r0.val = r.val

def tagSymArityHolds {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (sf : SourceFDSpec MS) (st : FDState C M MS sizes Meta D V) : Prop :=
  ∀ r, r ∈ st.msgs sf.ms → r.tag = sf.srcTag → r.fdKey.1.length = sf.symArity

def validState {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (constVal : Nat → V) (inv : FDInvSpec M MS)
    (st : FDState C M MS sizes Meta D V) : Prop :=
  (∀ os ∈ inv.oneShots, oneShotHolds constData constVal os st) ∧
  (∀ sf ∈ inv.sources, msgKeyedUniformVal constData sf.ms sf.srcTag sf.active st) ∧
  (∀ pm ∈ inv.provMaps, provMapHolds constData pm st) ∧
  (∀ dt ∈ inv.derived, derivedTagHolds constData dt st) ∧
  (∀ sf ∈ inv.sources, tagSymArityHolds sf st)

theorem validState_rename {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (p : GroupPerm sizes) (constData : Nat → D) (constVal : Nat → V) (inv : FDInvSpec M MS)
    (st : FDState C M MS sizes Meta D V) (hv : validState constData constVal inv st) :
    validState constData constVal inv (renameFDState p st) := by
  rcases hv with ⟨hOS, hSF, hPM, hDT, hAR⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro os hos ks hmap r' hr' htag heq
    rcases FinSet.mem_map.mp hr' with ⟨r, hr, rfl⟩
    have hkey : r.fdKey = (ks.map p.invFun, os.fixedDataIds.map constData) := by
      have hinv : renameFDKey p.inverse (renameFDKey p r.fdKey) =
          renameFDKey p.inverse (ks, os.fixedDataIds.map constData) := congrArg (renameFDKey p.inverse) heq
      rw [renameFDKey_inverse] at hinv
      exact hinv
    exact hOS os hos (ks.map p.invFun) hmap r hr htag hkey
  · intro sf hsf r1' r2' h1' h2' ht1 ht2 hact hfk
    rcases FinSet.mem_map.mp h1' with ⟨r1, h1, rfl⟩
    rcases FinSet.mem_map.mp h2' with ⟨r2, h2, rfl⟩
    exact hSF sf hsf r1 r2 h1 h2 ht1 ht2 hact ((renameFDKey_injective p).mp hfk)
  · intro pm hpm ks sks hpick hact
    have hpick' : pickCoords pm.symKeyCoords (ks.map p.invFun) = some (sks.map p.invFun) := by
      rw [pickCoords_map, hpick]; rfl
    rcases hPM pm hpm (ks.map p.invFun) (sks.map p.invFun) hpick' hact with ⟨r, hr, htag, hfk, hval⟩
    refine ⟨renameMsgRec p r, FinSet.mem_map.mpr ⟨r, hr, rfl⟩, htag, ?_, hval⟩
    simp only [renameMsgRec, hfk, renameFDKey, map_toFun_inv]
    rfl
  · intro dt hdt r' hr' htag hact
    rcases FinSet.mem_map.mp hr' with ⟨r, hr, rfl⟩
    rcases hDT dt hdt r hr htag hact with ⟨r0, hr0, ht0, hfk0, hv0⟩
    exact ⟨renameMsgRec p r0, FinSet.mem_map.mpr ⟨r0, hr0, rfl⟩, ht0, congrArg (renameFDKey p) hfk0, hv0⟩
  · intro sf hsf r' hr' htag
    rcases FinSet.mem_map.mp hr' with ⟨r, hr, rfl⟩
    simp only [renameMsgRec, renameFDKey, List.length_map]
    exact hAR sf hsf r hr htag

theorem tag_uniform_of_valid {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    [DecidableEq MS]
    (constData : Nat → D) (constVal : Nat → V) (inv : FDInvSpec M MS)
    (st : FDState C M MS sizes Meta D V) (hv : validState constData constVal inv st)
    (ms : MS) (tag : Nat) (active : ActiveGuard)
    (hcov : inv.sources.any (fun sf => decide (sf.ms = ms ∧ sf.srcTag = tag ∧ sf.active = active)) ||
            inv.derived.any (fun dt => decide (dt.ms = ms ∧ dt.dstTag = tag ∧ dt.active = active) &&
              inv.sources.any (fun sf => decide (sf.ms = ms ∧ sf.srcTag = dt.srcTag ∧ sf.active = active))) = true) :
    msgKeyedUniformVal constData ms tag active st := by
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with ⟨sf, hsf, rfl, rfl, rfl⟩ | ⟨dt, hdt, ⟨rfl, rfl, rfl⟩, ⟨sf, hsf, hms, hsrc, hact⟩⟩
  · exact hv.2.1 sf hsf
  · intro r1 r2 h1 h2 ht1 ht2 hact1 hfk
    rcases hv.2.2.2.1 dt hdt r1 h1 ht1 hact1 with ⟨s1, hs1, hst1, hfk1, hv1⟩
    have hact2 : isActive constData dt.active r2.fdKey.2 := hfk ▸ hact1
    rcases hv.2.2.2.1 dt hdt r2 h2 ht2 hact2 with ⟨s2, hs2, hst2, hfk2, hv2⟩
    have hsf' := hv.2.1 sf hsf
    rw [hms, hsrc, hact] at hsf'
    have hs_eq := hsf' s1 s2 hs1 hs2 hst1 hst2 (hfk1.symm ▸ hact1) (hfk1.trans (hfk.trans hfk2.symm))
    exact hv1.symm.trans (hs_eq.trans hv2)

-- Choice-bearing expressions & tests (`none` = empty-witness CHOOSE error).
inductive FDChoiceExpr (d : Nat) (M MS : Type) where
  | pure (spec : FDLeafSpec M)
  | constVal (cid : Nat)
  | ite (cond : FDPureTest d M MS) (yes no : FDChoiceExpr d M MS)
  | keyedProj (ms : MS) (tag : Nat) (targetKey : FDKeySpec M) (extraFilter : FDPureTest d M MS)
  | bindKeyedProj (ms : MS) (tag : Nat) (targetKey : FDKeySpec M) (extraFilter : FDPureTest d M MS)
      (body : FDChoiceExpr d M MS)

def evalKeyedProj {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (recRank : MsgRec sizes Meta D V → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool)
    (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V)
    (ms : MS) (tag : Nat) (targetKey : FDKeySpec M) (extraFilter : FDPureTest d M MS) : Option V :=
  match evalFDKeySpecOpt constData defaultData dataFn st env targetKey with
  | none => none
  | some fk =>
      (chooseMinPred recRank (fun r =>
        r ∈ st.msgs ms ∧ r.tag = tag ∧ r.fdKey = fk ∧
        extraFilter.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st
          { env with msgs := r :: env.msgs } = true)).map (·.val)

theorem evalKeyedProj_equivariant {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (p : GroupPerm sizes)
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (recRank : MsgRec sizes Meta D V → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool)
    (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V)
    (ms : MS) (tag : Nat) (targetKey : FDKeySpec M) (extraFilter : FDPureTest d M MS)
    (hagree : ∀ fk, evalFDKeySpecOpt constData defaultData dataFn st env targetKey = some fk →
      ∀ r1 r2, r1 ∈ st.msgs ms → r2 ∈ st.msgs ms → r1.tag = tag → r2.tag = tag →
        r1.fdKey = fk → r2.fdKey = fk → r1.val = r2.val) :
    evalKeyedProj constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn
      (renameFDState p st) (renameFDEnv p env) ms tag targetKey extraFilter =
    evalKeyedProj constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn
      st env ms tag targetKey extraFilter := by
  unfold evalKeyedProj
  rw [evalFDKeySpecOpt_rename]
  cases hfk : evalFDKeySpecOpt constData defaultData dataFn st env targetKey with
  | none => rfl
  | some fk =>
    simp only [Option.map_some]
    let P := fun r : MsgRec sizes Meta D V =>
      r ∈ st.msgs ms ∧ r.tag = tag ∧ r.fdKey = fk ∧
      extraFilter.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st
        { env with msgs := r :: env.msgs } = true
    let P' := fun r' : MsgRec sizes Meta D V =>
      r' ∈ (renameFDState p st).msgs ms ∧ r'.tag = tag ∧ r'.fdKey = renameFDKey p fk ∧
      extraFilter.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn
        (renameFDState p st) { renameFDEnv p env with msgs := r' :: (renameFDEnv p env).msgs } = true
    have hPiff : ∀ r, P' (renameMsgRec p r) ↔ P r := by
      intro r
      have hf := FDPureTest.equivariant p constData defaultData constVal dataToInt intToData intRank
        testFn dataFn valFn st extraFilter { env with msgs := r :: env.msgs }
      have hren : renameFDEnv p { env with msgs := r :: env.msgs } =
          { renameFDEnv p env with msgs := renameMsgRec p r :: (renameFDEnv p env).msgs } := rfl
      rw [hren] at hf
      dsimp only [P', P]
      rw [hf]
      simp only [renameFDState]
      rw [FinSet.mem_map_bij (renameMsgRec_right p) (renameMsgRec_inverse p), renameMsgRec_inverse]
      simp only [renameMsgRec, renameFDKey_injective]
    change (chooseMinPred recRank P').map (·.val) = (chooseMinPred recRank P).map (·.val)
    cases hm : chooseMinPred recRank P with
    | none =>
      have hemp := (chooseMinPred_eq_none recRank P).mp hm
      have hemp' : ∀ r', ¬ P' r' := by
        intro r' hr'
        have hr : P' (renameMsgRec p (renameMsgRec p.inverse r')) := by rw [renameMsgRec_right]; exact hr'
        exact hemp (renameMsgRec p.inverse r') ((hPiff _).mp hr)
      have hnone' : chooseMinPred recRank P' = none := (chooseMinPred_eq_none recRank P').mpr hemp'
      rw [hnone']
    | some r =>
      have hr : P r := chooseMinPred_mem recRank hm
      have hr' : P' (renameMsgRec p r) := (hPiff r).mpr hr
      cases hm' : chooseMinPred recRank P' with
      | none => exact absurd hr' ((chooseMinPred_eq_none recRank P').mp hm' (renameMsgRec p r))
      | some r' =>
        have hpr' : P' r' := chooseMinPred_mem recRank hm'
        have hpr_inv : P (renameMsgRec p.inverse r') := by
          apply (hPiff (renameMsgRec p.inverse r')).mp
          rw [renameMsgRec_right]; exact hpr'
        have hveq : (renameMsgRec p.inverse r').val = r.val :=
          hagree fk hfk _ _ hpr_inv.1 hr.1 hpr_inv.2.1 hr.2.1 hpr_inv.2.2.1 hr.2.2.1
        simp only [Option.map_some]
        exact congrArg some hveq

def FDChoiceExpr.eval {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (recRank : MsgRec sizes Meta D V → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool)
    (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V) : FDChoiceExpr d M MS → Option V
  | .pure spec => some (valFn spec.id (evalFDLeafSpec st env spec))
  | .constVal cid => some (constVal cid)
  | .ite cond yes no =>
      if cond.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env then
        yes.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env
      else
        no.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env
  | .keyedProj ms tag tk ef =>
      evalKeyedProj constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env ms tag tk ef
  | .bindKeyedProj ms tag tk ef body =>
      match evalKeyedProj constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env ms tag tk ef with
      | none => none
      | some v => body.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st
          { env with vals := v :: env.vals }

inductive FDChoiceTest (d : Nat) (M MS : Type) where
  | pure (t : FDPureTest d M MS)
  | conj (a b : FDChoiceTest d M MS)
  | disj (a b : FDChoiceTest d M MS)
  | neg (a : FDChoiceTest d M MS)
  | ite (cond : FDPureTest d M MS) (yes no : FDChoiceTest d M MS)
  | bindKeyedProj (ms : MS) (tag : Nat) (targetKey : FDKeySpec M) (extraFilter : FDPureTest d M MS)
      (body : FDChoiceTest d M MS)

def FDChoiceTest.eval {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (recRank : MsgRec sizes Meta D V → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool)
    (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V) : FDChoiceTest d M MS → Option Bool
  | .pure t => some (t.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env)
  | .conj a b =>
      match a.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env with
      | none => none
      | some false => some false
      | some true => b.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env
  | .disj a b =>
      match a.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env with
      | none => none
      | some true => some true
      | some false => b.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env
  | .neg a => (a.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env).map (!·)
  | .ite cond yes no =>
      if cond.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env then
        yes.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env
      else
        no.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env
  | .bindKeyedProj ms tag tk ef body =>
      match evalKeyedProj constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env ms tag tk ef with
      | none => none
      | some v => body.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st
          { env with vals := v :: env.vals }

-- Guard implication checkers for kernel-decidable inductive proof discharge.
def guardImpliesKeyAbsent {d : Nat} {M MS : Type} [DecidableEq M] [DecidableEq MS]
    (ms : MS) (tag : Nat) (ks : FDKeySpec M) : FDPureTest d M MS → Bool
  | .msgKeyAbsent ms' tag' ks' => decide (ms' = ms ∧ tag' = tag ∧ ks' = ks)
  | .conj a b => guardImpliesKeyAbsent ms tag ks a || guardImpliesKeyAbsent ms tag ks b
  | _ => false

theorem guardImpliesKeyAbsent_sound {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    [DecidableEq M] [DecidableEq MS]
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool) (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V)
    (ms : MS) (tag : Nat) (ks : FDKeySpec M) (g : FDPureTest d M MS)
    (hok : guardImpliesKeyAbsent ms tag ks g = true)
    (heval : g.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env = true) :
    ∀ fk, evalFDKeySpecOpt constData defaultData dataFn st env ks = some fk →
      ∀ r, r ∈ st.msgs ms → r.tag = tag → r.fdKey ≠ fk := by
  induction g with
  | msgKeyAbsent ms' tag' ks' =>
    simp only [guardImpliesKeyAbsent, decide_eq_true_eq] at hok
    rcases hok with ⟨rfl, rfl, rfl⟩
    intro fk hfk r hr htag heq
    simp only [FDPureTest.eval, hfk, FinSet.all_eq_true] at heval
    have hbad := heval r hr
    simp only [htag, heq, decide_true, Bool.and_self, Bool.not_true] at hbad
    cases hbad
  | conj a b iha ihb =>
    simp only [guardImpliesKeyAbsent, Bool.or_eq_true] at hok
    simp only [FDPureTest.eval, Bool.and_eq_true] at heval
    rcases hok with ha | hb
    · exact iha ha heval.1
    · exact ihb hb heval.2
  | _ => nomatch hok

def guardImpliesKeyAgree {d : Nat} {M MS : Type} [DecidableEq M] [DecidableEq MS]
    (ms : MS) (tag : Nat) (ks : FDKeySpec M) (valSpec : FDLeafSpec M) : FDPureTest d M MS → Bool
  | .msgKeyAgree ms' tag' ks' vs' => decide (ms' = ms ∧ tag' = tag ∧ ks' = ks ∧ vs' = valSpec)
  | .conj a b => guardImpliesKeyAgree ms tag ks valSpec a || guardImpliesKeyAgree ms tag ks valSpec b
  | _ => false

theorem guardImpliesKeyAgree_sound {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    [DecidableEq M] [DecidableEq MS]
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool) (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V)
    (ms : MS) (tag : Nat) (ks : FDKeySpec M) (valSpec : FDLeafSpec M) (g : FDPureTest d M MS)
    (hok : guardImpliesKeyAgree ms tag ks valSpec g = true)
    (heval : g.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env = true) :
    ∀ fk, evalFDKeySpecOpt constData defaultData dataFn st env ks = some fk →
      ∀ r, r ∈ st.msgs ms → r.tag = tag → r.fdKey = fk →
        r.val = valFn valSpec.id (evalFDLeafSpec st env valSpec) := by
  induction g with
  | msgKeyAgree ms' tag' ks' vs' =>
    simp only [guardImpliesKeyAgree, decide_eq_true_eq] at hok
    rcases hok with ⟨rfl, rfl, rfl, rfl⟩
    intro fk hfk r hr htag heq
    simp only [FDPureTest.eval, hfk, FinSet.all_eq_true] at heval
    have hok' := heval r hr
    simp only [htag, heq, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hok'
    exact hok'
  | conj a b iha ihb =>
    simp only [guardImpliesKeyAgree, Bool.or_eq_true] at hok
    simp only [FDPureTest.eval, Bool.and_eq_true] at heval
    rcases hok with ha | hb
    · exact iha ha heval.1
    · exact ihb hb heval.2
  | _ => nomatch hok

def guardImpliesMapConst {d : Nat} {M MS : Type} [DecidableEq M]
    (mapId : M) (krs : List FDKeyRef) (cid : Nat) : FDPureTest d M MS → Bool
  | .mapEqConst mid' krs' cid' => decide (mid' = mapId ∧ krs' = krs ∧ cid' = cid)
  | .conj a b => guardImpliesMapConst mapId krs cid a || guardImpliesMapConst mapId krs cid b
  | _ => false

theorem guardImpliesMapConst_sound {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    [DecidableEq M]
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool) (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V)
    (mapId : M) (krs : List FDKeyRef) (cid : Nat) (g : FDPureTest d M MS)
    (hok : guardImpliesMapConst mapId krs cid g = true)
    (heval : g.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env = true) :
    ∃ ks, evalKeyListOpt env krs = some ks ∧ (st.maps mapId ks).trackedVal = constVal cid := by
  induction g with
  | mapEqConst mid' krs' cid' =>
    simp only [guardImpliesMapConst, decide_eq_true_eq] at hok
    rcases hok with ⟨rfl, rfl, rfl⟩
    simp only [FDPureTest.eval] at heval
    cases hks : evalKeyListOpt env krs' with
    | none => rw [hks] at heval; cases heval
    | some ks =>
      rw [hks] at heval
      simp only [decide_eq_true_eq] at heval
      exact ⟨ks, rfl, heval⟩
  | conj a b iha ihb =>
    simp only [guardImpliesMapConst, Bool.or_eq_true] at hok
    simp only [FDPureTest.eval, Bool.and_eq_true] at heval
    rcases hok with ha | hb
    · exact iha ha heval.1
    · exact ihb hb heval.2
  | _ => nomatch hok

def guardImpliesMsgTag {d : Nat} {M MS : Type}
    (mi : Nat) (tag : Nat) : FDPureTest d M MS → Bool
  | .msgTagEq mi' tag' => decide (mi' = mi ∧ tag' = tag)
  | .conj a b => guardImpliesMsgTag mi tag a || guardImpliesMsgTag mi tag b
  | _ => false

theorem guardImpliesMsgTag_sound {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool) (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V)
    (mi : Nat) (tag : Nat) (g : FDPureTest d M MS)
    (hok : guardImpliesMsgTag mi tag g = true)
    (heval : g.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env = true) :
    ∃ r, env.msgs[mi]? = some r ∧ r.tag = tag := by
  induction g with
  | msgTagEq mi' tag' =>
    simp only [guardImpliesMsgTag, decide_eq_true_eq] at hok
    rcases hok with ⟨rfl, rfl⟩
    simp only [FDPureTest.eval] at heval
    cases hm : env.msgs[mi']? with
    | none => rw [hm] at heval; cases heval
    | some r =>
      rw [hm] at heval
      simp only [decide_eq_true_eq] at heval
      exact ⟨r, rfl, heval⟩
  | conj a b iha ihb =>
    simp only [guardImpliesMsgTag, Bool.or_eq_true] at hok
    simp only [FDPureTest.eval, Bool.and_eq_true] at heval
    rcases hok with ha | hb
    · exact iha ha heval.1
    · exact ihb hb heval.2
  | _ => nomatch hok

def guardImpliesDataNeq {d : Nat} {M MS : Type} [DecidableEq M]
    (dr : FDDataRef M) (cid : Nat) : FDPureTest d M MS → Bool
  | .dataNeqConst dr' cid' => decide (dr' = dr ∧ cid' = cid)
  | .neg (.dataEqConst dr' cid') => decide (dr' = dr ∧ cid' = cid)
  | .conj a b => guardImpliesDataNeq dr cid a || guardImpliesDataNeq dr cid b
  | _ => false

theorem guardImpliesDataNeq_sound {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    [DecidableEq M]
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool) (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V)
    (dr : FDDataRef M) (cid : Nat) (g : FDPureTest d M MS)
    (hok : guardImpliesDataNeq dr cid g = true)
    (heval : g.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env = true) :
    evalFDDataRef constData defaultData dataFn st env dr ≠ constData cid := by
  induction g with
  | dataNeqConst dr' cid' =>
    simp only [guardImpliesDataNeq, decide_eq_true_eq] at hok
    rcases hok with ⟨rfl, rfl⟩
    simp only [FDPureTest.eval, decide_eq_true_eq] at heval
    exact heval
  | neg inner _ =>
    cases inner with
    | dataEqConst dr' cid' =>
      simp only [guardImpliesDataNeq, decide_eq_true_eq] at hok
      rcases hok with ⟨rfl, rfl⟩
      simp only [FDPureTest.eval, Bool.not_eq_true', decide_eq_false_iff_not] at heval
      exact heval
    | _ => nomatch hok
  | conj a b iha ihb =>
    simp only [guardImpliesDataNeq, Bool.or_eq_true] at hok
    simp only [FDPureTest.eval, Bool.and_eq_true] at heval
    rcases hok with ha | hb
    · exact iha ha heval.1
    · exact ihb hb heval.2
  | _ => nomatch hok

def dataRefNeqConst {d : Nat} {M MS : Type} [DecidableEq M]
    (dr : FDDataRef M) (cid : Nat) (extraNeq : List (FDDataRef M × Nat)) (g : FDPureTest d M MS) : Bool :=
  (match dr with | .constData c' => decide (c' ≠ cid) | _ => false) ||
  extraNeq.any (fun item => decide (item.1 = dr ∧ item.2 = cid)) ||
  guardImpliesDataNeq dr cid g

theorem dataRefNeqConst_sound {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    [DecidableEq M]
    (constData : Nat → D) (hcdInj : ∀ i j, constData i = constData j → i = j)
    (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool) (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V)
    (dr : FDDataRef M) (cid : Nat) (extraNeq : List (FDDataRef M × Nat)) (g : FDPureTest d M MS)
    (hextra : ∀ item ∈ extraNeq, evalFDDataRef constData defaultData dataFn st env item.1 ≠ constData item.2)
    (hok : dataRefNeqConst dr cid extraNeq g = true)
    (heval : g.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env = true) :
    evalFDDataRef constData defaultData dataFn st env dr ≠ constData cid := by
  simp only [dataRefNeqConst, Bool.or_eq_true] at hok
  rcases hok with (hconst | hmem) | hguard
  · cases dr with
    | constData c' =>
      simp only [decide_eq_true_eq] at hconst
      intro heq
      exact hconst (hcdInj c' cid heq)
    | _ => cases hconst
  · simp only [List.any_eq_true, decide_eq_true_eq] at hmem
    rcases hmem with ⟨item, hitem, rfl, rfl⟩
    exact hextra item hitem
  · exact guardImpliesDataNeq_sound constData defaultData constVal dataToInt intToData intRank
      testFn dataFn valFn st env dr cid g hguard heval

def dataListNeqConsts {d : Nat} {M MS : Type} [DecidableEq M]
    (drs : List (FDDataRef M)) (cids : List Nat) (g : FDPureTest d M MS) : Bool :=
  decide (drs.length ≠ cids.length) ||
  (List.zip drs cids).any (fun pair => dataRefNeqConst pair.1 pair.2 [] g)

theorem dataListNeqConsts_sound {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    [DecidableEq M]
    (constData : Nat → D) (hcdInj : ∀ i j, constData i = constData j → i = j)
    (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool) (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V)
    (drs : List (FDDataRef M)) (cids : List Nat) (g : FDPureTest d M MS)
    (hok : dataListNeqConsts drs cids g = true)
    (heval : g.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env = true) :
    drs.map (evalFDDataRef constData defaultData dataFn st env) ≠ cids.map constData := by
  simp only [dataListNeqConsts, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hok
  intro heq
  rcases hok with hlen | ⟨⟨dr, cid⟩, hzip, hneq⟩
  · have hle := congrArg List.length heq
    simp only [List.length_map] at hle
    exact hlen hle
  · have hne := dataRefNeqConst_sound constData hcdInj defaultData constVal dataToInt intToData intRank
      testFn dataFn valFn st env dr cid [] g (fun _ h => nomatch h) hneq heval
    have hidx : ∀ (l1 : List (FDDataRef M)) (l2 : List Nat), (dr, cid) ∈ List.zip l1 l2 →
        l1.map (evalFDDataRef constData defaultData dataFn st env) = l2.map constData →
        evalFDDataRef constData defaultData dataFn st env dr = constData cid := by
      intro l1
      induction l1 with
      | nil => intro _ hm; simp at hm
      | cons a t ih =>
        intro l2 hm hmeq
        cases l2 with
        | nil => simp at hm
        | cons b s =>
          simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
          simp only [List.map_cons, List.cons.injEq] at hmeq
          rcases hm with ⟨rfl, rfl⟩ | htail
          · exact hmeq.1
          · exact ih s htail hmeq.2
    exact hne (hidx drs cids hzip heq)

def guardImpliesActive {d : Nat} {M MS : Type} [DecidableEq M]
    (active : ActiveGuard) (drs : List (FDDataRef M))
    (extraNeq : List (FDDataRef M × Nat)) (g : FDPureTest d M MS) : Bool :=
  match active with
  | none => true
  | some (coord, sentCid) =>
      match drs[coord]? with
      | none => false
      | some dr => dataRefNeqConst dr sentCid extraNeq g

theorem guardImpliesActive_sound {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    [DecidableEq M]
    (constData : Nat → D) (hcdInj : ∀ i j, constData i = constData j → i = j)
    (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool) (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V)
    (active : ActiveGuard) (drs : List (FDDataRef M))
    (extraNeq : List (FDDataRef M × Nat)) (g : FDPureTest d M MS)
    (hextra : ∀ item ∈ extraNeq, evalFDDataRef constData defaultData dataFn st env item.1 ≠ constData item.2)
    (hok : guardImpliesActive active drs extraNeq g = true)
    (heval : g.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env = true) :
    isActive constData active (drs.map (evalFDDataRef constData defaultData dataFn st env)) := by
  cases active with
  | none => trivial
  | some pair =>
    rcases pair with ⟨coord, sentCid⟩
    simp only [guardImpliesActive] at hok
    cases hdr : drs[coord]? with
    | none => rw [hdr] at hok; cases hok
    | some dr =>
      rw [hdr] at hok
      refine ⟨evalFDDataRef constData defaultData dataFn st env dr, ?_, ?_⟩
      · simp only [List.getElem?_map, hdr, Option.map_some]
      · exact dataRefNeqConst_sound constData hcdInj defaultData constVal dataToInt intToData intRank
          testFn dataFn valFn st env dr sentCid extraNeq g hextra hok heval

-- Extract `(dr, cid)` facts from an enclosing `ite` condition for yes/no branches.
def iteYesNeqs {d : Nat} {M MS : Type} : FDPureTest d M MS → List (FDDataRef M × Nat)
  | .dataNeqConst dr cid => [(dr, cid)]
  | .neg (.dataEqConst dr cid) => [(dr, cid)]
  | .conj a b => iteYesNeqs a ++ iteYesNeqs b
  | _ => []

def iteNoNeqs {d : Nat} {M MS : Type} : FDPureTest d M MS → List (FDDataRef M × Nat)
  | .dataEqConst dr cid => [(dr, cid)]
  | .disj a b => iteNoNeqs a ++ iteNoNeqs b
  | _ => []

theorem iteYesNeqs_sound {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool) (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V)
    (cond : FDPureTest d M MS)
    (ht : cond.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env = true) :
    ∀ item ∈ iteYesNeqs cond, evalFDDataRef constData defaultData dataFn st env item.1 ≠ constData item.2 := by
  induction cond with
  | dataNeqConst dr cid =>
    intro item hmem
    simp only [iteYesNeqs, List.mem_singleton] at hmem
    subst hmem
    simp only [FDPureTest.eval, decide_eq_true_eq] at ht
    exact ht
  | neg inner _ =>
    cases inner with
    | dataEqConst dr cid =>
      intro item hmem
      simp only [iteYesNeqs, List.mem_singleton] at hmem
      subst hmem
      simp only [FDPureTest.eval, Bool.not_eq_true', decide_eq_false_iff_not] at ht
      exact ht
    | _ => intro _ h; cases h
  | conj a b iha ihb =>
    simp only [FDPureTest.eval, Bool.and_eq_true] at ht
    intro item hmem
    simp only [iteYesNeqs, List.mem_append] at hmem
    rcases hmem with ha | hb
    · exact iha ht.1 item ha
    · exact ihb ht.2 item hb
  | _ => intro _ h; cases h

theorem iteNoNeqs_sound {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool) (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V)
    (cond : FDPureTest d M MS)
    (hf : cond.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env = false) :
    ∀ item ∈ iteNoNeqs cond, evalFDDataRef constData defaultData dataFn st env item.1 ≠ constData item.2 := by
  induction cond with
  | dataEqConst dr cid =>
    intro item hmem
    simp only [iteNoNeqs, List.mem_singleton] at hmem
    subst hmem
    simp only [FDPureTest.eval, decide_eq_false_iff_not] at hf
    exact hf
  | disj a b iha ihb =>
    simp only [FDPureTest.eval, Bool.or_eq_false_iff] at hf
    intro item hmem
    simp only [iteNoNeqs, List.mem_append] at hmem
    rcases hmem with ha | hb
    · exact iha hf.1 item ha
    · exact ihb hf.2 item hb
  | _ => intro _ h; cases h

def checkKeyedProjJustified {d : Nat} {M MS : Type} [DecidableEq M] [DecidableEq MS]
    (inv : FDInvSpec M MS) (extraNeq : List (FDDataRef M × Nat)) (g : FDPureTest d M MS)
    (ms : MS) (tag : Nat) (tk : FDKeySpec M) : Bool :=
  inv.sources.any (fun sf => decide (sf.ms = ms ∧ sf.srcTag = tag) && guardImpliesActive sf.active tk.dataKeys extraNeq g) ||
  inv.derived.any (fun dt => decide (dt.ms = ms ∧ dt.dstTag = tag) &&
    inv.sources.any (fun sf => decide (sf.ms = ms ∧ sf.srcTag = dt.srcTag ∧ sf.active = dt.active)) &&
    guardImpliesActive dt.active tk.dataKeys extraNeq g)

theorem checkKeyedProjJustified_sound {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    [DecidableEq M] [DecidableEq MS]
    (constData : Nat → D) (hcdInj : ∀ i j, constData i = constData j → i = j)
    (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool) (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (inv : FDInvSpec M MS) (st : FDState C M MS sizes Meta D V) (hv : validState constData constVal inv st)
    (env : FDEnv sizes Meta D V) (extraNeq : List (FDDataRef M × Nat)) (g : FDPureTest d M MS)
    (hextra : ∀ item ∈ extraNeq, evalFDDataRef constData defaultData dataFn st env item.1 ≠ constData item.2)
    (heval : g.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env = true)
    (ms : MS) (tag : Nat) (tk : FDKeySpec M)
    (hok : checkKeyedProjJustified inv extraNeq g ms tag tk = true) :
    ∀ fk, evalFDKeySpecOpt constData defaultData dataFn st env tk = some fk →
      ∀ r1 r2, r1 ∈ st.msgs ms → r2 ∈ st.msgs ms → r1.tag = tag → r2.tag = tag →
        r1.fdKey = fk → r2.fdKey = fk → r1.val = r2.val := by
  simp only [checkKeyedProjJustified, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  intro fk hfk r1 r2 h1 h2 ht1 ht2 hfk1 hfk2
  have hfk_data : fk.2 = tk.dataKeys.map (evalFDDataRef constData defaultData dataFn st env) := by
    unfold evalFDKeySpecOpt at hfk
    cases hsk : evalKeyListOpt env tk.symKeys with
    | none => rw [hsk] at hfk; cases hfk
    | some sks =>
      rw [hsk] at hfk
      injection hfk with hpair
      rw [← hpair]
  rcases hok with ⟨sf, hsf, ⟨rfl, rfl⟩, hact⟩ | ⟨dt, hdt, ⟨⟨rfl, rfl⟩, ⟨sf, hsf, hms, hsrc, hactEq⟩⟩, hact⟩
  · have ha := guardImpliesActive_sound constData hcdInj defaultData constVal dataToInt intToData intRank
      testFn dataFn valFn st env sf.active tk.dataKeys extraNeq g hextra hact heval
    rw [← hfk_data, ← hfk1] at ha
    exact hv.2.1 sf hsf r1 r2 h1 h2 ht1 ht2 ha (hfk1.trans hfk2.symm)
  · have ha := guardImpliesActive_sound constData hcdInj defaultData constVal dataToInt intToData intRank
      testFn dataFn valFn st env dt.active tk.dataKeys extraNeq g hextra hact heval
    rw [← hfk_data, ← hfk1] at ha
    have hcov : inv.sources.any (fun sf => decide (sf.ms = dt.ms ∧ sf.srcTag = dt.dstTag ∧ sf.active = dt.active)) ||
        inv.derived.any (fun dt' => decide (dt'.ms = dt.ms ∧ dt'.dstTag = dt.dstTag ∧ dt'.active = dt.active) &&
          inv.sources.any (fun sf => decide (sf.ms = dt.ms ∧ sf.srcTag = dt'.srcTag ∧ sf.active = dt.active))) = true := by
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨dt, hdt, ⟨rfl, rfl, rfl⟩, sf, hsf, hms, hsrc, hactEq⟩
    exact tag_uniform_of_valid constData constVal inv st hv dt.ms dt.dstTag dt.active hcov
      r1 r2 h1 h2 ht1 ht2 ha (hfk1.trans hfk2.symm)

def FDDataRef.isValFree {M : Type} : FDDataRef M → Bool
  | .leaf _ => false
  | _ => true

theorem evalFDDataRef_pushVal {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (defaultData : D) (dataFn : Nat → FDLeafArgs Meta D V → D)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V) (v : V) (dr : FDDataRef M)
    (hvf : dr.isValFree = true) :
    evalFDDataRef constData defaultData dataFn st { env with vals := v :: env.vals } dr =
      evalFDDataRef constData defaultData dataFn st env dr := by
  cases dr with
  | leaf _ => cases hvf
  | mapTrackedData mid krs ci =>
    simp only [evalFDDataRef, evalKeyListOpt_env_eq (env0 := env) (env1 := { env with vals := v :: env.vals }) rfl rfl krs]
  | _ => rfl

def guardValFreeNeqs {d : Nat} {M MS : Type} : FDPureTest d M MS → List (FDDataRef M × Nat)
  | .dataNeqConst dr cid => if dr.isValFree then [(dr, cid)] else []
  | .neg (.dataEqConst dr cid) => if dr.isValFree then [(dr, cid)] else []
  | .conj a b => guardValFreeNeqs a ++ guardValFreeNeqs b
  | _ => []

def iteYesValFreeNeqs {d : Nat} {M MS : Type} (cond : FDPureTest d M MS) : List (FDDataRef M × Nat) :=
  (iteYesNeqs cond).filter (fun item => item.1.isValFree)

def iteNoValFreeNeqs {d : Nat} {M MS : Type} (cond : FDPureTest d M MS) : List (FDDataRef M × Nat) :=
  (iteNoNeqs cond).filter (fun item => item.1.isValFree)

theorem guardValFreeNeqs_sound {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool) (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V)
    (g : FDPureTest d M MS)
    (heval : g.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env = true) :
    ∀ item ∈ guardValFreeNeqs g,
      item.1.isValFree = true ∧ evalFDDataRef constData defaultData dataFn st env item.1 ≠ constData item.2 := by
  induction g with
  | dataNeqConst dr cid =>
    intro item hmem
    simp only [guardValFreeNeqs] at hmem
    cases hvf : dr.isValFree
    · rw [hvf] at hmem; cases hmem
    · rw [hvf] at hmem
      simp only [↓reduceIte, List.mem_singleton] at hmem
      subst hmem
      simp only [FDPureTest.eval, decide_eq_true_eq] at heval
      exact ⟨hvf, heval⟩
  | neg inner _ =>
    cases inner with
    | dataEqConst dr cid =>
      intro item hmem
      simp only [guardValFreeNeqs] at hmem
      cases hvf : dr.isValFree
      · rw [hvf] at hmem; cases hmem
      · rw [hvf] at hmem
        simp only [↓reduceIte, List.mem_singleton] at hmem
        subst hmem
        simp only [FDPureTest.eval, Bool.not_eq_true', decide_eq_false_iff_not] at heval
        exact ⟨hvf, heval⟩
    | _ => intro _ h; cases h
  | conj a b iha ihb =>
    simp only [FDPureTest.eval, Bool.and_eq_true] at heval
    intro item hmem
    simp only [guardValFreeNeqs, List.mem_append] at hmem
    rcases hmem with ha | hb
    · exact iha heval.1 item ha
    · exact ihb heval.2 item hb
  | _ => intro _ h; cases h

def checkChoiceExprJustified {d : Nat} {M MS : Type} [DecidableEq M] [DecidableEq MS]
    (inv : FDInvSpec M MS) (neqs : List (FDDataRef M × Nat)) :
    FDChoiceExpr d M MS → Bool
  | .pure _ => true
  | .constVal _ => true
  | .ite cond yes no =>
      checkChoiceExprJustified inv (iteYesValFreeNeqs cond ++ neqs) yes &&
      checkChoiceExprJustified inv (iteNoValFreeNeqs cond ++ neqs) no
  | .keyedProj ms tag tk _ => checkKeyedProjJustified inv neqs (.truth true : FDPureTest d M MS) ms tag tk
  | .bindKeyedProj ms tag tk _ body =>
      checkKeyedProjJustified inv neqs (.truth true : FDPureTest d M MS) ms tag tk &&
      checkChoiceExprJustified inv neqs body

theorem FDChoiceExpr.equivariant {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    [DecidableEq M] [DecidableEq MS]
    (p : GroupPerm sizes)
    (constData : Nat → D) (hcdInj : ∀ i j, constData i = constData j → i = j)
    (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (recRank : MsgRec sizes Meta D V → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool) (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (inv : FDInvSpec M MS) (st : FDState C M MS sizes Meta D V) (hv : validState constData constVal inv st)
    (e : FDChoiceExpr d M MS) (env : FDEnv sizes Meta D V)
    (neqs : List (FDDataRef M × Nat))
    (hneqs : ∀ item ∈ neqs, item.1.isValFree = true ∧ evalFDDataRef constData defaultData dataFn st env item.1 ≠ constData item.2)
    (hok : checkChoiceExprJustified inv neqs e = true) :
    e.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn
      (renameFDState p st) (renameFDEnv p env) =
    e.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env := by
  induction e generalizing env neqs with
  | pure spec => simp only [FDChoiceExpr.eval, evalFDLeafSpec_rename]
  | constVal _ => rfl
  | ite cond yes no ihy ihn =>
    simp only [checkChoiceExprJustified, Bool.and_eq_true] at hok
    simp only [FDChoiceExpr.eval, FDPureTest.equivariant]
    cases hc : cond.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : ∀ item ∈ iteNoValFreeNeqs cond ++ neqs,
          item.1.isValFree = true ∧ evalFDDataRef constData defaultData dataFn st env item.1 ≠ constData item.2 := by
        intro item hm
        rcases List.mem_append.mp hm with h1 | h2
        · have ⟨h1m, hvf⟩ := List.mem_filter.mp h1
          exact ⟨hvf, iteNoNeqs_sound constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env cond hc item h1m⟩
        · exact hneqs item h2
      exact ihn env (iteNoValFreeNeqs cond ++ neqs) hne hok.2
    · simp only [↓reduceIte]
      have hne : ∀ item ∈ iteYesValFreeNeqs cond ++ neqs,
          item.1.isValFree = true ∧ evalFDDataRef constData defaultData dataFn st env item.1 ≠ constData item.2 := by
        intro item hm
        rcases List.mem_append.mp hm with h1 | h2
        · have ⟨h1m, hvf⟩ := List.mem_filter.mp h1
          exact ⟨hvf, iteYesNeqs_sound constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env cond hc item h1m⟩
        · exact hneqs item h2
      exact ihy env (iteYesValFreeNeqs cond ++ neqs) hne hok.1
  | keyedProj ms tag tk ef =>
    simp only [FDChoiceExpr.eval]
    have hagree := checkKeyedProjJustified_sound constData hcdInj defaultData constVal dataToInt intToData intRank
      testFn dataFn valFn inv st hv env neqs (.truth true) (fun it hm => (hneqs it hm).2) rfl ms tag tk hok
    exact evalKeyedProj_equivariant p constData defaultData constVal dataToInt intToData intRank recRank
      testFn dataFn valFn st env ms tag tk ef hagree
  | bindKeyedProj ms tag tk ef body ihb =>
    simp only [checkChoiceExprJustified, Bool.and_eq_true] at hok
    simp only [FDChoiceExpr.eval]
    have hagree := checkKeyedProjJustified_sound constData hcdInj defaultData constVal dataToInt intToData intRank
      testFn dataFn valFn inv st hv env neqs (.truth true) (fun it hm => (hneqs it hm).2) rfl ms tag tk hok.1
    rw [evalKeyedProj_equivariant p constData defaultData constVal dataToInt intToData intRank recRank
      testFn dataFn valFn st env ms tag tk ef hagree]
    cases evalKeyedProj constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env ms tag tk ef with
    | none => rfl
    | some v =>
      have hneqs' : ∀ item ∈ neqs,
          item.1.isValFree = true ∧
          evalFDDataRef constData defaultData dataFn st { env with vals := v :: env.vals } item.1 ≠ constData item.2 := by
        intro item hm
        have ⟨hvf, hne⟩ := hneqs item hm
        exact ⟨hvf, (evalFDDataRef_pushVal constData defaultData dataFn st env v item.1 hvf).symm ▸ hne⟩
      exact ihb { env with vals := v :: env.vals } neqs hneqs' hok.2

def checkChoiceTestJustified {d : Nat} {M MS : Type} [DecidableEq M] [DecidableEq MS]
    (inv : FDInvSpec M MS) (neqs : List (FDDataRef M × Nat)) :
    FDChoiceTest d M MS → Bool
  | .pure _ => true
  | .conj a b => checkChoiceTestJustified inv neqs a && checkChoiceTestJustified inv neqs b
  | .disj a b => checkChoiceTestJustified inv neqs a && checkChoiceTestJustified inv neqs b
  | .neg a => checkChoiceTestJustified inv neqs a
  | .ite cond yes no =>
      checkChoiceTestJustified inv (iteYesValFreeNeqs cond ++ neqs) yes &&
      checkChoiceTestJustified inv (iteNoValFreeNeqs cond ++ neqs) no
  | .bindKeyedProj ms tag tk _ body =>
      checkKeyedProjJustified inv neqs (.truth true : FDPureTest d M MS) ms tag tk &&
      checkChoiceTestJustified inv neqs body

theorem FDChoiceTest.equivariant {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    [DecidableEq M] [DecidableEq MS]
    (p : GroupPerm sizes)
    (constData : Nat → D) (hcdInj : ∀ i j, constData i = constData j → i = j)
    (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (recRank : MsgRec sizes Meta D V → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool) (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (inv : FDInvSpec M MS) (st : FDState C M MS sizes Meta D V) (hv : validState constData constVal inv st)
    (t : FDChoiceTest d M MS) (env : FDEnv sizes Meta D V)
    (neqs : List (FDDataRef M × Nat))
    (hneqs : ∀ item ∈ neqs, item.1.isValFree = true ∧ evalFDDataRef constData defaultData dataFn st env item.1 ≠ constData item.2)
    (hok : checkChoiceTestJustified inv neqs t = true) :
    t.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn
      (renameFDState p st) (renameFDEnv p env) =
    t.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env := by
  induction t generalizing env neqs with
  | pure pt => simp only [FDChoiceTest.eval, FDPureTest.equivariant]
  | conj a b iha ihb =>
    simp only [checkChoiceTestJustified, Bool.and_eq_true] at hok
    simp only [FDChoiceTest.eval]
    rw [iha env neqs hneqs hok.1]
    cases a.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env with
    | none => rfl
    | some bval => cases bval with | false => rfl | true => exact ihb env neqs hneqs hok.2
  | disj a b iha ihb =>
    simp only [checkChoiceTestJustified, Bool.and_eq_true] at hok
    simp only [FDChoiceTest.eval]
    rw [iha env neqs hneqs hok.1]
    cases a.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env with
    | none => rfl
    | some bval => cases bval with | true => rfl | false => exact ihb env neqs hneqs hok.2
  | neg a iha =>
    simp only [checkChoiceTestJustified] at hok
    simp only [FDChoiceTest.eval]
    rw [iha env neqs hneqs hok]
  | ite cond yes no ihy ihn =>
    simp only [checkChoiceTestJustified, Bool.and_eq_true] at hok
    simp only [FDChoiceTest.eval, FDPureTest.equivariant]
    cases hc : cond.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : ∀ item ∈ iteNoValFreeNeqs cond ++ neqs,
          item.1.isValFree = true ∧ evalFDDataRef constData defaultData dataFn st env item.1 ≠ constData item.2 := by
        intro item hm
        rcases List.mem_append.mp hm with h1 | h2
        · have ⟨h1m, hvf⟩ := List.mem_filter.mp h1
          exact ⟨hvf, iteNoNeqs_sound constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env cond hc item h1m⟩
        · exact hneqs item h2
      exact ihn env (iteNoValFreeNeqs cond ++ neqs) hne hok.2
    · simp only [↓reduceIte]
      have hne : ∀ item ∈ iteYesValFreeNeqs cond ++ neqs,
          item.1.isValFree = true ∧ evalFDDataRef constData defaultData dataFn st env item.1 ≠ constData item.2 := by
        intro item hm
        rcases List.mem_append.mp hm with h1 | h2
        · have ⟨h1m, hvf⟩ := List.mem_filter.mp h1
          exact ⟨hvf, iteYesNeqs_sound constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env cond hc item h1m⟩
        · exact hneqs item h2
      exact ihy env (iteYesValFreeNeqs cond ++ neqs) hne hok.1
  | bindKeyedProj ms tag tk ef body ihb =>
    simp only [checkChoiceTestJustified, Bool.and_eq_true] at hok
    simp only [FDChoiceTest.eval]
    have hagree := checkKeyedProjJustified_sound constData hcdInj defaultData constVal dataToInt intToData intRank
      testFn dataFn valFn inv st hv env neqs (.truth true) (fun it hm => (hneqs it hm).2) rfl ms tag tk hok.1
    rw [evalKeyedProj_equivariant p constData defaultData constVal dataToInt intToData intRank recRank
      testFn dataFn valFn st env ms tag tk ef hagree]
    cases evalKeyedProj constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env ms tag tk ef with
    | none => rfl
    | some v =>
      have hneqs' : ∀ item ∈ neqs,
          item.1.isValFree = true ∧
          evalFDDataRef constData defaultData dataFn st { env with vals := v :: env.vals } item.1 ≠ constData item.2 := by
        intro item hm
        have ⟨hvf, hne⟩ := hneqs item hm
        exact ⟨hvf, (evalFDDataRef_pushVal constData defaultData dataFn st env v item.1 hvf).symm ▸ hne⟩
      exact ihb { env with vals := v :: env.vals } neqs hneqs' hok.2

-- Initialization, transition writes, and step branches.
structure MapInitSpec where
  initDataIds : List Nat
  initValId : Nat
  initMetaId : Nat

structure FDInitBranch (M MS : Type) where
  mapInit : M → MapInitSpec
  msgEmpty : MS → Bool

inductive FDMapWriteKind (d : Nat) (M MS : Type) where
  | constVal (cid : Nat) (metaSpec : FDLeafSpec M)
  | keepTracked (metaSpec : FDLeafSpec M)
  | copyFromMsg (msgIdx : Nat) (metaSpec : FDLeafSpec M)
  | general (dataRefs : List (FDDataRef M)) (valExpr : FDChoiceExpr d M MS) (metaSpec : FDLeafSpec M)

structure FDMapWrite (d : Nat) (M MS : Type) where
  mapId : M
  keyRefs : List FDKeyRef
  kind : FDMapWriteKind d M MS

def FDMapWrite.apply {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    [DecidableEq M]
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (recRank : MsgRec sizes Meta D V → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool)
    (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (metaFn : Nat → FDLeafArgs Meta D V → Meta)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V)
    (cur : M → List (Key sizes) → MapEntry Meta D V) (w : FDMapWrite d M MS) :
    Option (M → List (Key sizes) → MapEntry Meta D V) :=
  match evalKeyListOpt env w.keyRefs with
  | none => some cur
  | some tks =>
      match w.kind with
      | .constVal cid mspec =>
          let entry : MapEntry Meta D V := {
            trackedData := (cur w.mapId tks).trackedData,
            trackedVal := constVal cid,
            extraMeta := metaFn mspec.id (evalFDLeafSpec st env mspec)
          }
          some (fun m ks => if m = w.mapId ∧ ks = tks then entry else cur m ks)
      | .keepTracked mspec =>
          let old := cur w.mapId tks
          let entry : MapEntry Meta D V := { old with extraMeta := metaFn mspec.id (evalFDLeafSpec st env mspec) }
          some (fun m ks => if m = w.mapId ∧ ks = tks then entry else cur m ks)
      | .copyFromMsg mi mspec =>
          match env.msgs[mi]? with
          | none => some cur
          | some r =>
              let entry : MapEntry Meta D V := {
                trackedData := r.fdKey.2,
                trackedVal := r.val,
                extraMeta := metaFn mspec.id (evalFDLeafSpec st env mspec)
              }
              some (fun m ks => if m = w.mapId ∧ ks = tks then entry else cur m ks)
      | .general drs vexpr mspec =>
          (vexpr.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env).map
            (fun v =>
              let entry : MapEntry Meta D V := {
                trackedData := drs.map (evalFDDataRef constData defaultData dataFn st env),
                trackedVal := v,
                extraMeta := metaFn mspec.id (evalFDLeafSpec st env mspec)
              }
              fun m ks => if m = w.mapId ∧ ks = tks then entry else cur m ks)

def applyFDMapWrites {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    [DecidableEq M]
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (recRank : MsgRec sizes Meta D V → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool)
    (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (metaFn : Nat → FDLeafArgs Meta D V → Meta)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V)
    (writes : List (FDMapWrite d M MS)) : Option (M → List (Key sizes) → MapEntry Meta D V) :=
  writes.foldlM (FDMapWrite.apply constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn metaFn st env) st.maps

inductive FDMsgValSource (d : Nat) (M MS : Type) where
  | expr (e : FDChoiceExpr d M MS)
  | fromMapSlot (mapId : M) (keyRefs : List FDKeyRef)
  | fromMsg (msgIdx : Nat)

inductive FDMsgStep (d : Nat) (M MS : Type) where
  | keep
  | insert (tag : Nat) (fdKey : FDKeySpec M) (extraKeys : List FDKeyRef)
      (metaSpec : FDLeafSpec M) (valSrc : FDMsgValSource d M MS)

def FDMsgStep.eval {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (recRank : MsgRec sizes Meta D V → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool)
    (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (metaFn : Nat → FDLeafArgs Meta D V → Meta)
    (st : FDState C M MS sizes Meta D V) (env : FDEnv sizes Meta D V) (ms : MS) :
    FDMsgStep d M MS → Option (FinSet (MsgRec sizes Meta D V))
  | .keep => some (st.msgs ms)
  | .insert tag ks eks mspec valSrc =>
      let metaV := metaFn mspec.id (evalFDLeafSpec st env mspec)
      match evalKeyListOpt env eks with
      | none => some (st.msgs ms)
      | some ex =>
          match valSrc with
          | .expr vexpr =>
              match evalFDKeySpecOpt constData defaultData dataFn st env ks with
              | none => some (st.msgs ms)
              | some fk =>
                  (vexpr.eval constData defaultData constVal dataToInt intToData intRank recRank testFn dataFn valFn st env).map
                    (fun v => FinSet.insert { tag := tag, fdKey := fk, extraKeys := ex, meta_ := metaV, val := v } (st.msgs ms))
          | .fromMapSlot mid krs =>
              match evalKeyListOpt env ks.symKeys, evalKeyListOpt env krs with
              | some sks, some mks =>
                  let entry := st.maps mid mks
                  some (FinSet.insert { tag := tag, fdKey := (sks, entry.trackedData), extraKeys := ex, meta_ := metaV, val := entry.trackedVal } (st.msgs ms))
              | _, _ => some (st.msgs ms)
          | .fromMsg mi =>
              match env.msgs[mi]? with
              | none => some (st.msgs ms)
              | some r =>
                  some (FinSet.insert { tag := tag, fdKey := r.fdKey, extraKeys := ex, meta_ := metaV, val := r.val } (st.msgs ms))

structure ExtremumBind (d : Nat) (M MS : Type) where
  isMax : Bool
  ms : MS
  baseDataId : Nat
  filter : FDPureTest d M MS
  projCoord : Nat

def evalExtremums {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool)
    (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) :
    FDEnv sizes Meta D V → List (ExtremumBind d M MS) → FDEnv sizes Meta D V
  | env, [] => env
  | env, eb :: rest =>
      let filtered := (st.msgs eb.ms).filter (fun r =>
        eb.filter.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st
          { env with msgs := r :: env.msgs })
      let ints := filtered.map (fun r => dataToInt (r.fdKey.2[eb.projCoord]?.getD defaultData))
      let z := ints.chooseExtremum eb.isMax intRank (dataToInt (constData eb.baseDataId))
      evalExtremums constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st
        { env with datas := intToData z :: env.datas } rest

theorem evalExtremums_rename {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (p : GroupPerm sizes)
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool)
    (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) :
    ∀ (ebs : List (ExtremumBind d M MS)) (env : FDEnv sizes Meta D V),
      evalExtremums constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn
        (renameFDState p st) (renameFDEnv p env) ebs =
      renameFDEnv p (evalExtremums constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env ebs)
  | [], _ => rfl
  | eb :: rest, env => by
    simp only [evalExtremums]
    have hints :
        (((renameFDState p st).msgs eb.ms).filter (fun r =>
          eb.filter.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn
            (renameFDState p st) { renameFDEnv p env with msgs := r :: (renameFDEnv p env).msgs })).map
            (fun r => dataToInt (r.fdKey.2[eb.projCoord]?.getD defaultData)) =
        ((st.msgs eb.ms).filter (fun r =>
          eb.filter.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn
            st { env with msgs := r :: env.msgs })).map
            (fun r => dataToInt (r.fdKey.2[eb.projCoord]?.getD defaultData)) := by
      apply FinSet.ext
      intro z
      simp only [renameFDState, FinSet.mem_map, FinSet.mem_filter]
      constructor
      · rintro ⟨r', ⟨⟨r, hr, rfl⟩, hf'⟩, rfl⟩
        have hp := FDPureTest.equivariant p constData defaultData constVal dataToInt intToData intRank
          testFn dataFn valFn st eb.filter { env with msgs := r :: env.msgs }
        have hren : renameFDEnv p { env with msgs := r :: env.msgs } =
            { renameFDEnv p env with msgs := renameMsgRec p r :: (renameFDEnv p env).msgs } := rfl
        rw [hren] at hp
        exact ⟨r, ⟨hr, hp.symm.trans hf'⟩, rfl⟩
      · rintro ⟨r, ⟨hr, hf⟩, rfl⟩
        have hp := FDPureTest.equivariant p constData defaultData constVal dataToInt intToData intRank
          testFn dataFn valFn st eb.filter { env with msgs := r :: env.msgs }
        have hren : renameFDEnv p { env with msgs := r :: env.msgs } =
            { renameFDEnv p env with msgs := renameMsgRec p r :: (renameFDEnv p env).msgs } := rfl
        rw [hren] at hp
        exact ⟨renameMsgRec p r, ⟨⟨r, hr, rfl⟩, hp.trans hf⟩, rfl⟩
    rw [hints]
    exact evalExtremums_rename p constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st rest
      { env with datas := intToData (FinSet.chooseExtremum eb.isMax intRank (dataToInt (constData eb.baseDataId))
        (((st.msgs eb.ms).filter (fun r =>
          eb.filter.eval constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn
            st { env with msgs := r :: env.msgs })).map
          (fun r => dataToInt (r.fdKey.2[eb.projCoord]?.getD defaultData)))) :: env.datas }

theorem evalExtremums_preserves {C M MS : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (constData : Nat → D) (defaultData : D) (constVal : Nat → V)
    (dataToInt : D → Int) (intToData : Int → D) (intRank : Int → Nat)
    (testFn : Nat → FDLeafArgs Meta D V → Bool)
    (dataFn : Nat → FDLeafArgs Meta D V → D)
    (valFn : Nat → FDLeafArgs Meta D V → V)
    (st : FDState C M MS sizes Meta D V) :
    ∀ (ebs : List (ExtremumBind d M MS)) (env : FDEnv sizes Meta D V),
      let env' := evalExtremums constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st env ebs
      env'.keys = env.keys ∧ env'.subsets = env.subsets ∧ env'.msgs = env.msgs ∧ env'.vals = env.vals
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | _ :: rest, env => evalExtremums_preserves constData defaultData constVal dataToInt intToData intRank testFn dataFn valFn st rest _

structure FDStepBranch (d : Nat) (M MS : Type) where
  kSubsets : List (GroupMask d × Nat)
  msgBinders : List MS
  preGuard : FDPureTest d M MS
  extremums : List (ExtremumBind d M MS)
  midGuard : FDPureTest d M MS
  postGuard : FDChoiceTest d M MS
  mapWrites : List (FDMapWrite d M MS)
  msgSteps : MS → FDMsgStep d M MS

-- Kernel-decidable invariant & choice-justification checkers.
def checkInitOneShot {M MS : Type} (os : OneShotSpec M MS) (ib : FDInitBranch M MS) : Bool :=
  ib.msgEmpty os.ms

def checkInitSource {M MS : Type} (sf : SourceFDSpec MS) (ib : FDInitBranch M MS) : Bool :=
  ib.msgEmpty sf.ms

def checkInitProvMap {M MS : Type} (pm : ProvMapSpec M MS) (ib : FDInitBranch M MS) : Bool :=
  match pm.active with
  | none => false
  | some (coord, sentCid) =>
      match (ib.mapInit pm.mapId).initDataIds[coord]? with
      | some c => decide (c = sentCid)
      | none => true

def checkInitDerived {M MS : Type} (dt : DerivedTagSpec MS) (ib : FDInitBranch M MS) : Bool :=
  ib.msgEmpty dt.ms

def checkStepOneShot {d : Nat} {M MS : Type} [DecidableEq M] [DecidableEq MS]
    (os : OneShotSpec M MS) (b : FDStepBranch d M MS) : Bool :=
  let writesOk := b.mapWrites.all (fun w =>
    if w.mapId = os.mapId then
      match w.kind with
      | .constVal cid _ => decide (cid ≠ os.freshValId)
      | .keepTracked _ => true
      | _ => false
    else true)
  let msgOk := match b.msgSteps os.ms with
    | .keep => true
    | .insert tag ks _ _ valSrc =>
        if tag = os.srcTag then
          match valSrc with
          | .expr _ =>
              dataListNeqConsts ks.dataKeys os.fixedDataIds b.midGuard ||
              (b.extremums.isEmpty && dataListNeqConsts ks.dataKeys os.fixedDataIds b.preGuard) ||
              b.mapWrites.any (fun w =>
                decide (w.mapId = os.mapId ∧ w.keyRefs = ks.symKeys) &&
                match w.kind with | .constVal cid _ => decide (cid ≠ os.freshValId) | _ => false)
          | _ => false
        else true
  writesOk && msgOk

def checkStepSource {d : Nat} {M MS : Type} [DecidableEq M] [DecidableEq MS]
    (inv : FDInvSpec M MS) (sf : SourceFDSpec MS) (b : FDStepBranch d M MS) : Bool :=
  match b.msgSteps sf.ms with
  | .keep => true
  | .insert tag ks _ _ valSrc =>
      if tag = sf.srcTag then
        decide (ks.symKeys.length = sf.symArity) &&
        match valSrc with
        | .expr vexpr =>
            guardImpliesKeyAbsent sf.ms sf.srcTag ks b.midGuard ||
            (b.extremums.isEmpty && guardImpliesKeyAbsent sf.ms sf.srcTag ks b.preGuard) ||
            (match vexpr with
             | .pure vs =>
                 guardImpliesKeyAgree sf.ms sf.srcTag ks vs b.midGuard ||
                 (b.extremums.isEmpty && guardImpliesKeyAgree sf.ms sf.srcTag ks vs b.preGuard)
             | _ => false) ||
            inv.oneShots.any (fun os =>
              decide (os.ms = sf.ms ∧ os.srcTag = sf.srcTag ∧ ks.dataKeys = os.fixedDataIds.map FDDataRef.constData) &&
              (guardImpliesMapConst os.mapId ks.symKeys os.freshValId b.preGuard ||
               guardImpliesMapConst os.mapId ks.symKeys os.freshValId b.midGuard))
        | _ => false
      else true

def pickKeyRefs : List Nat → List FDKeyRef → Option (List FDKeyRef)
  | [], _ => some []
  | i :: rest, krs =>
      match krs[i]?, pickKeyRefs rest krs with
      | some kr, some restKrs => some (kr :: restKrs)
      | _, _ => none

def checkStepProvMap {d : Nat} {M MS : Type} [DecidableEq M] [DecidableEq MS]
    (inv : FDInvSpec M MS) (pm : ProvMapSpec M MS) (b : FDStepBranch d M MS) : Bool :=
  b.mapWrites.all (fun w =>
    if w.mapId = pm.mapId then
      match w.kind with
      | .keepTracked _ => true
      | .copyFromMsg mi _ =>
          inv.sources.any (fun sf => decide (sf.ms = pm.ms ∧ sf.srcTag = pm.srcTag ∧ sf.symArity = pm.symKeyCoords.length)) &&
          (match b.msgBinders[mi]? with | some ms' => decide (ms' = pm.ms) | none => false) &&
          guardImpliesMsgTag mi pm.srcTag b.preGuard &&
          (match pickKeyRefs pm.symKeyCoords w.keyRefs with
           | some skrs =>
               (List.range skrs.length).all (fun idx =>
                 match skrs[idx]? with
                 | some kr => decide (kr = FDKeyRef.msgFDKey mi idx)
                 | none => false)
           | none => false)
      | _ => false
    else true)

def checkStepDerived {d : Nat} {M MS : Type} [DecidableEq M] [DecidableEq MS]
    (inv : FDInvSpec M MS) (dt : DerivedTagSpec MS) (b : FDStepBranch d M MS) : Bool :=
  match b.msgSteps dt.ms with
  | .keep => true
  | .insert tag ks _ _ valSrc =>
      if tag = dt.dstTag then
        match valSrc with
        | .fromMapSlot mid krs =>
            inv.provMaps.any (fun pm =>
              decide (pm.mapId = mid ∧ pm.ms = dt.ms ∧ pm.srcTag = dt.srcTag ∧ pm.active = dt.active) &&
              decide (pickKeyRefs pm.symKeyCoords krs = some ks.symKeys))
        | .fromMsg mi =>
            (match b.msgBinders[mi]? with | some ms' => decide (ms' = dt.ms) | none => false) &&
            (guardImpliesMsgTag mi dt.srcTag b.preGuard ||
             inv.derived.any (fun dt2 =>
               decide (dt2.ms = dt.ms ∧ dt2.srcTag = dt.srcTag ∧ dt2.active = dt.active) &&
               guardImpliesMsgTag mi dt2.dstTag b.preGuard))
        | .expr _ => false
      else true

def checkStepBranchChoices {d : Nat} {M MS : Type} [DecidableEq M] [DecidableEq MS]
    (inv : FDInvSpec M MS) (allMS : List MS) (b : FDStepBranch d M MS) : Bool :=
  let neqs := guardValFreeNeqs b.midGuard ++ (if b.extremums.isEmpty then guardValFreeNeqs b.preGuard else [])
  checkChoiceTestJustified inv neqs b.postGuard &&
  b.mapWrites.all (fun w =>
    match w.kind with
    | .general _ ve _ => checkChoiceExprJustified inv neqs ve
    | _ => true) &&
  allMS.all (fun ms =>
    match b.msgSteps ms with
    | .keep => true
    | .insert _ _ _ _ valSrc =>
        match valSrc with
        | .expr ve => checkChoiceExprJustified inv neqs ve
        | _ => true)

structure FDOperations (d : Nat) (M MS IB B : Type) where
  inv : FDInvSpec M MS
  initBranch : IB → FDInitBranch M MS
  stepBranch : B → FDStepBranch d M MS
  observation : FDChoiceTest d M MS
  initObservation : FDChoiceTest d M MS := FDChoiceTest.pure (FDPureTest.truth true)
  constraintTest : FDChoiceTest d M MS := FDChoiceTest.pure (FDPureTest.truth true)
  actionConstraintTest : FDPureTest d M MS := FDPureTest.truth true
  actionObservation : FDPureTest d M MS := FDPureTest.truth true

def checkOpsValid {d : Nat} {M MS IB B : Type} [DecidableEq M] [DecidableEq MS]
    (allMS : List MS) (allIB : List IB) (allB : List B) (ops : FDOperations d M MS IB B) : Bool :=
  allIB.all (fun ib =>
    let br := ops.initBranch ib
    ops.inv.oneShots.all (fun os => checkInitOneShot os br) &&
    ops.inv.sources.all (fun sf => checkInitSource sf br) &&
    ops.inv.provMaps.all (fun pm => checkInitProvMap pm br) &&
    ops.inv.derived.all (fun dt => checkInitDerived dt br)) &&
  allB.all (fun b =>
    let br := ops.stepBranch b
    ops.inv.oneShots.all (fun os => checkStepOneShot os br) &&
    ops.inv.sources.all (fun sf => checkStepSource ops.inv sf br) &&
    ops.inv.provMaps.all (fun pm => checkStepProvMap ops.inv pm br) &&
    ops.inv.derived.all (fun dt => checkStepDerived ops.inv dt br) &&
    checkStepBranchChoices ops.inv allMS br) &&
  checkChoiceTestJustified ops.inv [] ops.observation &&
  checkChoiceTestJustified ops.inv [] ops.initObservation &&
  checkChoiceTestJustified ops.inv [] ops.constraintTest

structure FDSemantics (d : Nat) (sizes : Fin d → Nat) (C M MS Meta D V IB B W : Type) where
  constData : Nat → D
  constData_inj : ∀ i j, constData i = constData j → i = j
  defaultData : D
  constVal : Nat → V
  constVal_inj : ∀ i j, constVal i = constVal j → i = j
  initMeta : Nat → C → Meta
  dataToInt : D → Int
  intToData : Int → D
  intRank : Int → Nat
  recRank : MsgRec sizes Meta D V → Nat
  initCore : IB → C → Prop
  stepTest : B → C → W → Nat → FDLeafArgs Meta D V → Bool
  stepData : B → C → W → Nat → FDLeafArgs Meta D V → D
  stepVal : B → C → W → Nat → FDLeafArgs Meta D V → V
  stepMeta : B → C → W → Nat → FDLeafArgs Meta D V → Meta
  coreStep : B → C → W → C → Prop
  obsTest : C → Nat → FDLeafArgs Meta D V → Bool
  obsData : C → Nat → FDLeafArgs Meta D V → D
  obsVal : C → Nat → FDLeafArgs Meta D V → V
  actionTest : C → C → Nat → FDLeafArgs Meta D V → Bool
  actionData : C → C → Nat → FDLeafArgs Meta D V → D
  actionVal : C → C → Nat → FDLeafArgs Meta D V → V

structure FDModel (d : Nat) (sizes : Fin d → Nat) (C M MS Meta D V IB B W : Type)
    [DecidableEq M] [DecidableEq MS] where
  ops : FDOperations d M MS IB B
  sem : FDSemantics d sizes C M MS Meta D V IB B W
  allMS : List MS
  completeMS : ∀ ms : MS, ms ∈ allMS
  allIB : List IB
  completeIB : ∀ ib : IB, ib ∈ allIB
  allB : List B
  completeB : ∀ b : B, b ∈ allB
  opsValid : checkOpsValid allMS allIB allB ops = true

namespace FDModel
variable {d : Nat} {sizes : Fin d → Nat} {C M MS Meta D V IB B W : Type}
variable [DecidableEq M] [DecidableEq MS]
variable (m : FDModel d sizes C M MS Meta D V IB B W)

abbrev RState (_m : FDModel d sizes C M MS Meta D V IB B W) := FDState C M MS sizes Meta D V

def valid (st : m.RState) : Prop :=
  validState m.sem.constData m.sem.constVal m.ops.inv st

abbrev ValidState := { st : m.RState // m.valid st }

def renameValid (p : GroupPerm sizes) (s : m.ValidState) : m.ValidState :=
  ⟨renameFDState p s.val, validState_rename p m.sem.constData m.sem.constVal m.ops.inv s.val s.property⟩

def bindKSubsets {d : Nat} {sizes : Fin d → Nat} (subs : Nat → (Key sizes → Bool)) :
    List (GroupMask d × Nat) → Prop
  | [] => True
  | (mask, card) :: rest =>
      (∀ k, subs 0 k = true → mask k.1 = true) ∧ countKeys sizes mask (subs 0) = card ∧
      bindKSubsets (fun i => subs (i + 1)) rest

theorem bindKSubsets_rename {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) :
    ∀ (specs : List (GroupMask d × Nat)) (subs : Nat → (Key sizes → Bool)),
      bindKSubsets (renameSubs p subs) specs ↔ bindKSubsets subs specs
  | [], _ => Iff.rfl
  | (mask, card) :: rest, subs => by
    simp only [bindKSubsets]
    have hshift : (fun i => renameSubs p subs (i + 1)) = renameSubs p (fun i => subs (i + 1)) := rfl
    rw [hshift, bindKSubsets_rename p rest (fun i => subs (i + 1))]
    change (∀ k, subs 0 (p.invFun k) = true → mask k.1 = true) ∧
        countKeys sizes mask (fun k => subs 0 (p.invFun k)) = card ∧ _ ↔ _
    rw [countKeys_rename p mask (subs 0)]
    constructor
    · rintro ⟨hm, hc, hr⟩
      refine ⟨fun k hk => ?_, hc, hr⟩
      exact hm (p.toFun k) (by rwa [p.left])
    · rintro ⟨hm, hc, hr⟩
      exact ⟨fun k hk => hm (p.invFun k) hk, hc, hr⟩

def bindMsgsOk (st : FDState C M MS sizes Meta D V) : List MS → List (MsgRec sizes Meta D V) → Prop
  | [], [] => True
  | ms :: rest, r :: rs => r ∈ st.msgs ms ∧ bindMsgsOk st rest rs
  | _, _ => False

theorem bindMsgsOk_rename (p : GroupPerm sizes) (st : FDState C M MS sizes Meta D V) :
    ∀ (specs : List MS) (rs : List (MsgRec sizes Meta D V)),
      bindMsgsOk (renameFDState p st) specs (rs.map (renameMsgRec p)) ↔ bindMsgsOk st specs rs
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | ms :: rest, r :: rs => by
    simp only [bindMsgsOk, List.map_cons, renameFDState,
      FinSet.mem_map_bij (renameMsgRec_right p) (renameMsgRec_inverse p), renameMsgRec_inverse]
    exact and_congr Iff.rfl (bindMsgsOk_rename p st rest rs)

theorem bindMsgsOk_getElem (st : FDState C M MS sizes Meta D V) :
    ∀ {specs : List MS} {rs : List (MsgRec sizes Meta D V)} {mi : Nat} {ms : MS} {r : MsgRec sizes Meta D V},
      bindMsgsOk st specs rs → specs[mi]? = some ms → rs[mi]? = some r → r ∈ st.msgs ms
  | [], [], _, _, _, _, hs, _ => by simp at hs
  | ms' :: rest, r' :: rs, 0, ms, r, ⟨hr, _⟩, hs, hr' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs hr'
    subst hs; subst hr'; exact hr
  | _ :: rest, _ :: rs, mi + 1, ms, r, ⟨_, hrest⟩, hs, hr' =>
    bindMsgsOk_getElem st hrest hs hr'

def emptyEnv (_m : FDModel d sizes C M MS Meta D V IB B W)
    (keys : Environment (Key sizes)) (subs : Nat → (Key sizes → Bool))
    (ms : List (MsgRec sizes Meta D V)) : FDEnv sizes Meta D V where
  keys := keys
  subsets := subs
  msgs := ms
  datas := []
  vals := []

def initBranchHolds (ib : IB) (st : m.RState) : Prop :=
  let br := m.ops.initBranch ib
  m.sem.initCore ib st.core ∧
  (∀ mp ks, st.maps mp ks = {
    trackedData := (br.mapInit mp).initDataIds.map m.sem.constData,
    trackedVal := m.sem.constVal (br.mapInit mp).initValId,
    extraMeta := m.sem.initMeta (br.mapInit mp).initMetaId st.core
  }) ∧
  (∀ ms, br.msgEmpty ms = true → st.msgs ms = FinSet.empty)

def stepBranchHolds (b : B) (st t : m.RState) : Prop :=
  let br := m.ops.stepBranch b
  ∃ (w : W) (keys : Environment (Key sizes)) (subs : Nat → (Key sizes → Bool)) (msList : List (MsgRec sizes Meta D V)),
    bindKSubsets subs br.kSubsets ∧
    bindMsgsOk st br.msgBinders msList ∧
    let env0 := m.emptyEnv keys subs msList
    br.preGuard.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env0 = true ∧
    let env1 := evalExtremums m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env0 br.extremums
    br.midGuard.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env1 = true ∧
    br.postGuard.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env1 = some true ∧
    m.sem.coreStep b st.core w t.core ∧
    applyFDMapWrites m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
      (m.sem.stepMeta b st.core w) st env1 br.mapWrites = some t.maps ∧
    (∀ ms, (br.msgSteps ms).eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
      (m.sem.stepMeta b st.core w) st env1 ms = some (t.msgs ms))

def branchHasError (b : B) (st : m.RState) : Prop :=
  let br := m.ops.stepBranch b
  ∃ (w : W) (keys : Environment (Key sizes)) (subs : Nat → (Key sizes → Bool)) (msList : List (MsgRec sizes Meta D V)),
    bindKSubsets subs br.kSubsets ∧
    bindMsgsOk st br.msgBinders msList ∧
    let env0 := m.emptyEnv keys subs msList
    br.preGuard.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env0 = true ∧
    let env1 := evalExtremums m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env0 br.extremums
    br.midGuard.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env1 = true ∧
    match br.postGuard.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env1 with
    | none => True
    | some false => False
    | some true =>
        applyFDMapWrites m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
          m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
          (m.sem.stepMeta b st.core w) st env1 br.mapWrites = none ∨
        ∃ ms : MS, (br.msgSteps ms).eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
          m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
          (m.sem.stepMeta b st.core w) st env1 ms = none

def rawConcrete : System m.RState where
  initial st := ∃ ib : IB, m.initBranchHolds ib st
  next st t := ∃ b : B, m.stepBranchHolds b st t
  safe st :=
    (∀ keys subs,
      m.ops.observation.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
        m.sem.recRank (m.sem.obsTest st.core) (m.sem.obsData st.core) (m.sem.obsVal st.core)
        st (m.emptyEnv keys subs []) = some true) ∧
    (∀ b : B, ¬ m.branchHasError b st)

-- Inductive invariant proof from `opsValid`.
private theorem opsValid_parts :
    (∀ ib : IB,
      let br := m.ops.initBranch ib
      (∀ os ∈ m.ops.inv.oneShots, checkInitOneShot os br = true) ∧
      (∀ sf ∈ m.ops.inv.sources, checkInitSource sf br = true) ∧
      (∀ pm ∈ m.ops.inv.provMaps, checkInitProvMap pm br = true) ∧
      (∀ dt ∈ m.ops.inv.derived, checkInitDerived dt br = true)) ∧
    (∀ b : B,
      let br := m.ops.stepBranch b
      (∀ os ∈ m.ops.inv.oneShots, checkStepOneShot os br = true) ∧
      (∀ sf ∈ m.ops.inv.sources, checkStepSource m.ops.inv sf br = true) ∧
      (∀ pm ∈ m.ops.inv.provMaps, checkStepProvMap m.ops.inv pm br = true) ∧
      (∀ dt ∈ m.ops.inv.derived, checkStepDerived m.ops.inv dt br = true) ∧
      checkStepBranchChoices m.ops.inv m.allMS br = true) ∧
    checkChoiceTestJustified m.ops.inv [] m.ops.observation = true ∧
    checkChoiceTestJustified m.ops.inv [] m.ops.initObservation = true ∧
    checkChoiceTestJustified m.ops.inv [] m.ops.constraintTest = true := by
  have h := m.opsValid
  unfold checkOpsValid at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun ib => ?_, fun b => ?_, h.1.1.2, h.1.2, h.2⟩
  · have hib := h.1.1.1.1 ib (m.completeIB ib)
    exact ⟨hib.1.1.1, hib.1.1.2, hib.1.2, hib.2⟩
  · have hb := h.1.1.1.2 b (m.completeB b)
    exact ⟨hb.1.1.1.1, hb.1.1.1.2, hb.1.1.2, hb.1.2, hb.2⟩

theorem initial_valid (st : m.RState) (hi : m.rawConcrete.initial st) : m.valid st := by
  rcases hi with ⟨ib, _, hmaps, hmsgs⟩
  have ⟨hOS, hSF, hPM, hDT⟩ := m.opsValid_parts.1 ib
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro os hos ks _ r hr
    rw [hmsgs os.ms (hOS os hos)] at hr
    exact absurd hr FinSet.not_mem_empty
  · intro sf hsf r1 _ h1
    rw [hmsgs sf.ms (hSF sf hsf)] at h1
    exact absurd h1 FinSet.not_mem_empty
  · intro pm hpm ks sks _ hact
    have hc := hPM pm hpm
    simp only [checkInitProvMap] at hc
    cases hpa : pm.active with
    | none => rw [hpa] at hc; cases hc
    | some pair =>
      rcases pair with ⟨coord, sentCid⟩
      rw [hpa] at hc hact
      dsimp only [] at hc
      rw [hmaps pm.mapId ks] at hact
      rcases hact with ⟨d, hd, hne⟩
      simp only [List.getElem?_map] at hd
      cases hget : ((m.ops.initBranch ib).mapInit pm.mapId).initDataIds[coord]? with
      | none => rw [hget] at hd; cases hd
      | some c =>
        rw [hget] at hd hc
        simp only [Option.map_some, Option.some.injEq] at hd
        simp only [decide_eq_true_eq] at hc
        subst hc; exact absurd hd.symm hne
  · intro dt hdt r hr
    rw [hmsgs dt.ms (hDT dt hdt)] at hr
    exact absurd hr FinSet.not_mem_empty
  · intro sf hsf r hr
    rw [hmsgs sf.ms (hSF sf hsf)] at hr
    exact absurd hr FinSet.not_mem_empty

private theorem msgStep_monotone {b : B} {st : m.RState} {w : W} {env : FDEnv sizes Meta D V}
    {ms : MS} {nextMs : FinSet (MsgRec sizes Meta D V)}
    (heval : ((m.ops.stepBranch b).msgSteps ms).eval m.sem.constData m.sem.defaultData m.sem.constVal
      m.sem.dataToInt m.sem.intToData m.sem.intRank m.sem.recRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
      (m.sem.stepMeta b st.core w) st env ms = some nextMs) :
    ∀ r, r ∈ st.msgs ms → r ∈ nextMs := by
  intro r hr
  cases hstep : (m.ops.stepBranch b).msgSteps ms with
  | keep =>
    rw [hstep] at heval; simp only [FDMsgStep.eval, Option.some.injEq] at heval
    exact heval ▸ hr
  | insert tag ks eks mspec valSrc =>
    rw [hstep] at heval; simp only [FDMsgStep.eval] at heval
    cases heks : evalKeyListOpt env eks with
    | none => rw [heks] at heval; simp only [Option.some.injEq] at heval; exact heval ▸ hr
    | some ex =>
      rw [heks] at heval; dsimp only [] at heval
      cases valSrc with
      | expr ve =>
        cases hfk : evalFDKeySpecOpt m.sem.constData m.sem.defaultData (m.sem.stepData b st.core w) st env ks with
        | none => rw [hfk] at heval; simp only [Option.some.injEq] at heval; exact heval ▸ hr
        | some fk =>
          rw [hfk] at heval; dsimp only [] at heval
          cases hv : ve.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
              m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env with
          | none => rw [hv] at heval; cases heval
          | some v =>
            rw [hv] at heval; simp only [Option.map_some, Option.some.injEq] at heval
            rw [← heval]; exact FinSet.mem_insert.mpr (Or.inr hr)
      | fromMapSlot mid krs =>
        dsimp only [] at heval
        cases hsk : evalKeyListOpt env ks.symKeys with
        | none => rw [hsk] at heval; simp only [Option.some.injEq] at heval; exact heval ▸ hr
        | some sks =>
          cases hm : evalKeyListOpt env krs with
          | none => rw [hsk, hm] at heval; simp only [Option.some.injEq] at heval; exact heval ▸ hr
          | some mks =>
            rw [hsk, hm] at heval; simp only [Option.some.injEq] at heval
            rw [← heval]; exact FinSet.mem_insert.mpr (Or.inr hr)
      | fromMsg mi =>
        dsimp only [] at heval
        cases hm : env.msgs[mi]? with
        | none => rw [hm] at heval; simp only [Option.some.injEq] at heval; exact heval ▸ hr
        | some rm =>
          rw [hm] at heval; simp only [Option.some.injEq] at heval
          rw [← heval]; exact FinSet.mem_insert.mpr (Or.inr hr)

private theorem foldlM_mapWrites_oneShot {b : B} {st : m.RState} {w : W} {env : FDEnv sizes Meta D V}
    (mapId : M) (freshValId : Nat) :
    ∀ (writes : List (FDMapWrite d M MS)) (cur next : M → List (Key sizes) → MapEntry Meta D V),
      writes.all (fun wr => if wr.mapId = mapId then
        match wr.kind with | .constVal cid _ => decide (cid ≠ freshValId) | .keepTracked _ => true | _ => false
        else true) = true →
      writes.foldlM (FDMapWrite.apply m.sem.constData m.sem.defaultData m.sem.constVal
        m.sem.dataToInt m.sem.intToData m.sem.intRank m.sem.recRank
        (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
        (m.sem.stepMeta b st.core w) st env) cur = some next →
      ∀ ks, (next mapId ks).trackedVal = m.sem.constVal freshValId →
        (cur mapId ks).trackedVal = m.sem.constVal freshValId ∧
        ∀ wr ∈ writes, wr.mapId = mapId →
          (match wr.kind with | .constVal cid _ => cid ≠ freshValId | _ => False) →
          evalKeyListOpt env wr.keyRefs ≠ some ks
  | [], cur, next, _, hfold => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at hfold
    subst hfold
    intro ks hks
    exact ⟨hks, fun _ h => nomatch h⟩
  | wr :: rest, cur, next, hall, hfold => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [List.foldlM_cons, bind, Option.bind_eq_bind] at hfold
    cases hstep : FDMapWrite.apply m.sem.constData m.sem.defaultData m.sem.constVal
        m.sem.dataToInt m.sem.intToData m.sem.intRank m.sem.recRank
        (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
        (m.sem.stepMeta b st.core w) st env cur wr with
    | none => rw [hstep] at hfold; cases hfold
    | some mid =>
      rw [hstep] at hfold
      simp only [Option.bind_some] at hfold
      intro ks hks
      have ⟨hmid, hrest⟩ := foldlM_mapWrites_oneShot mapId freshValId rest mid next hall.2 hfold ks hks
      have hcur_and_wr : (cur mapId ks).trackedVal = m.sem.constVal freshValId ∧
          (wr.mapId = mapId → (match wr.kind with | .constVal cid _ => cid ≠ freshValId | _ => False) →
            evalKeyListOpt env wr.keyRefs ≠ some ks) := by
        unfold FDMapWrite.apply at hstep
        cases hkrs : evalKeyListOpt env wr.keyRefs with
        | none =>
          rw [hkrs] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
          exact ⟨hmid, fun _ _ h => by cases h⟩
        | some tks =>
          rw [hkrs] at hstep; dsimp only [] at hstep
          by_cases hmeq : wr.mapId = mapId
          · subst hmeq
            have hok := hall.1
            simp only [↓reduceIte] at hok
            cases hwk : wr.kind with
            | constVal cid mspec =>
              rw [hwk] at hstep hok
              simp only [Option.some.injEq] at hstep
              simp only [decide_eq_true_eq] at hok
              subst hstep
              by_cases hkeq : ks = tks
              · subst hkeq
                simp only [and_self, ↓reduceIte] at hmid
                exact absurd (m.sem.constVal_inj cid freshValId hmid) hok
              · simp only [hkeq, and_false, ↓reduceIte] at hmid
                exact ⟨hmid, fun _ _ heq => hkeq (Option.some.inj heq).symm⟩
            | keepTracked mspec =>
              rw [hwk] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
              by_cases hkeq : ks = tks
              · subst hkeq; simp only [and_self, ↓reduceIte] at hmid; exact ⟨hmid, fun _ hf => False.elim hf⟩
              · simp only [hkeq, and_false, ↓reduceIte] at hmid; exact ⟨hmid, fun _ hf => False.elim hf⟩
            | copyFromMsg _ _ => rw [hwk] at hok; cases hok
            | general _ _ _ => rw [hwk] at hok; cases hok
          · have hneq : ¬ (mapId = wr.mapId ∧ ks = tks) := fun h => hmeq h.1.symm
            cases hwk : wr.kind with
            | constVal cid mspec =>
              rw [hwk] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
              simp only [hneq, ↓reduceIte] at hmid
              exact ⟨hmid, fun h => absurd h hmeq⟩
            | keepTracked mspec =>
              rw [hwk] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
              simp only [hneq, ↓reduceIte] at hmid
              exact ⟨hmid, fun h => absurd h hmeq⟩
            | copyFromMsg mi mspec =>
              rw [hwk] at hstep; dsimp only [] at hstep
              cases hm : env.msgs[mi]? with
              | none => rw [hm] at hstep; simp only [Option.some.injEq] at hstep; subst hstep; exact ⟨hmid, fun h => absurd h hmeq⟩
              | some _ =>
                rw [hm] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
                simp only [hneq, ↓reduceIte] at hmid; exact ⟨hmid, fun h => absurd h hmeq⟩
            | general drs ve mspec =>
              rw [hwk] at hstep; dsimp only [] at hstep
              cases hv : ve.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
                  m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env with
              | none => rw [hv] at hstep; cases hstep
              | some _ =>
                rw [hv] at hstep; simp only [Option.map_some, Option.some.injEq] at hstep; subst hstep
                simp only [hneq, ↓reduceIte] at hmid; exact ⟨hmid, fun h => absurd h hmeq⟩
      refine ⟨hcur_and_wr.1, fun wr' hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hcur_and_wr.2
      · exact hrest wr' htail

private theorem pickKeyRefs_sound {env : FDEnv sizes Meta D V} :
    ∀ (coords : List Nat) (krs : List FDKeyRef) (ks : List (Key sizes)) (skrs : List FDKeyRef),
      evalKeyListOpt env krs = some ks →
      pickKeyRefs coords krs = some skrs →
      ∃ sks, evalKeyListOpt env skrs = some sks ∧ pickCoords coords ks = some sks
  | [], _, _, _, _, hpick => by
    simp only [pickKeyRefs, Option.some.injEq] at hpick
    subst hpick
    exact ⟨[], rfl, rfl⟩
  | c :: rest, krs, ks, skrs, heval, hpick => by
    simp only [pickKeyRefs] at hpick
    cases hkr : krs[c]? with
    | none => rw [hkr] at hpick; cases hpick
    | some kr =>
      cases hrest : pickKeyRefs rest krs with
      | none => rw [hkr, hrest] at hpick; cases hpick
      | some restKrs =>
        rw [hkr, hrest] at hpick
        simp only [Option.some.injEq] at hpick
        subst hpick
        have hget : ∀ (l : List FDKeyRef) (vals : List (Key sizes)) (idx : Nat) (kr0 : FDKeyRef),
            evalKeyListOpt env l = some vals → l[idx]? = some kr0 →
            ∃ k, evalFDKeyRefOpt env kr0 = some k ∧ vals[idx]? = some k := by
          intro l
          induction l with
          | nil => intro _ _ _ _ h; simp at h
          | cons a t ih =>
            intro vals idx kr0 hev hgi
            simp only [evalKeyListOpt] at hev
            cases ha : evalFDKeyRefOpt env a with
            | none => rw [ha] at hev; cases hev
            | some ka =>
              cases ht : evalKeyListOpt env t with
              | none => rw [ha, ht] at hev; cases hev
              | some kt =>
                rw [ha, ht] at hev; simp only [Option.some.injEq] at hev; subst hev
                cases idx with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi; subst hgi
                  exact ⟨ka, ha, rfl⟩
                | succ n =>
                  exact ih kt n kr0 ht hgi
        obtain ⟨k0, hk0, hks0⟩ := hget krs ks c kr heval hkr
        obtain ⟨sks_rest, hsk_eval, hsk_pick⟩ := pickKeyRefs_sound rest krs ks restKrs heval hrest
        refine ⟨k0 :: sks_rest, ?_, ?_⟩
        · simp only [evalKeyListOpt, hk0, hsk_eval]
        · simp only [pickCoords, hks0, hsk_pick]

private theorem evalKeyListOpt_length {env : FDEnv sizes Meta D V} :
    ∀ {krs : List FDKeyRef} {ks : List (Key sizes)},
      evalKeyListOpt env krs = some ks → ks.length = krs.length
  | [], _, h => by simp only [evalKeyListOpt, Option.some.injEq] at h; subst h; rfl
  | kr :: rest, ks, h => by
    simp only [evalKeyListOpt] at h
    cases hk : evalFDKeyRefOpt env kr with
    | none => rw [hk] at h; cases h
    | some k =>
      cases hr : evalKeyListOpt env rest with
      | none => rw [hk, hr] at h; cases h
      | some ks' =>
        rw [hk, hr] at h; simp only [Option.some.injEq] at h; subst h
        simp only [List.length_cons, evalKeyListOpt_length hr]

private theorem pickKeyRefs_length :
    ∀ {coords : List Nat} {krs skrs : List FDKeyRef},
      pickKeyRefs coords krs = some skrs → skrs.length = coords.length
  | [], _, _, h => by simp only [pickKeyRefs, Option.some.injEq] at h; subst h; rfl
  | c :: rest, krs, skrs, h => by
    simp only [pickKeyRefs] at h
    cases hk : krs[c]? with
    | none => rw [hk] at h; cases h
    | some kr =>
      cases hr : pickKeyRefs rest krs with
      | none => rw [hk, hr] at h; cases h
      | some restSkrs =>
        rw [hk, hr] at h; simp only [Option.some.injEq] at h; subst h
        simp only [List.length_cons, pickKeyRefs_length hr]

private theorem foldlM_mapWrites_provMap {b : B} {st : m.RState} {w : W}
    {env0 env1 : FDEnv sizes Meta D V}
    (pm : ProvMapSpec M MS)
    (hv : m.valid st)
    (hbind : bindMsgsOk st (m.ops.stepBranch b).msgBinders env0.msgs)
    (hmsgs_eq : env1.msgs = env0.msgs)
    (hpre : (m.ops.stepBranch b).preGuard.eval m.sem.constData m.sem.defaultData m.sem.constVal
      m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env0 = true) :
    ∀ (writes : List (FDMapWrite d M MS)) (cur next : M → List (Key sizes) → MapEntry Meta D V),
      (∀ ks sks, pickCoords pm.symKeyCoords ks = some sks →
        isActive m.sem.constData pm.active (cur pm.mapId ks).trackedData →
        ∃ r, r ∈ st.msgs pm.ms ∧ r.tag = pm.srcTag ∧
          r.fdKey = (sks, (cur pm.mapId ks).trackedData) ∧ r.val = (cur pm.mapId ks).trackedVal) →
      writes.all (fun wr => if wr.mapId = pm.mapId then
        match wr.kind with
        | .keepTracked _ => true
        | .copyFromMsg mi _ =>
            m.ops.inv.sources.any (fun sf => decide (sf.ms = pm.ms ∧ sf.srcTag = pm.srcTag ∧ sf.symArity = pm.symKeyCoords.length)) &&
            (match (m.ops.stepBranch b).msgBinders[mi]? with | some ms' => decide (ms' = pm.ms) | none => false) &&
            guardImpliesMsgTag mi pm.srcTag (m.ops.stepBranch b).preGuard &&
            (match pickKeyRefs pm.symKeyCoords wr.keyRefs with
             | some skrs =>
                 (List.range skrs.length).all (fun idx =>
                   match skrs[idx]? with
                   | some kr => decide (kr = FDKeyRef.msgFDKey mi idx)
                   | none => false)
             | none => false)
        | _ => false
        else true) = true →
      writes.foldlM (FDMapWrite.apply m.sem.constData m.sem.defaultData m.sem.constVal
        m.sem.dataToInt m.sem.intToData m.sem.intRank m.sem.recRank
        (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
        (m.sem.stepMeta b st.core w) st env1) cur = some next →
      ∀ ks sks, pickCoords pm.symKeyCoords ks = some sks →
        isActive m.sem.constData pm.active (next pm.mapId ks).trackedData →
        ∃ r, r ∈ st.msgs pm.ms ∧ r.tag = pm.srcTag ∧
          r.fdKey = (sks, (next pm.mapId ks).trackedData) ∧ r.val = (next pm.mapId ks).trackedVal
  | [], cur, next, hcur, _, hfold => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at hfold; subst hfold; exact hcur
  | wr :: rest, cur, next, hcur, hall, hfold => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [List.foldlM_cons, bind, Option.bind_eq_bind] at hfold
    cases hstep : FDMapWrite.apply m.sem.constData m.sem.defaultData m.sem.constVal
        m.sem.dataToInt m.sem.intToData m.sem.intRank m.sem.recRank
        (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
        (m.sem.stepMeta b st.core w) st env1 cur wr with
    | none => rw [hstep] at hfold; cases hfold
    | some mid =>
      rw [hstep] at hfold
      simp only [Option.bind_some] at hfold
      have hmid : ∀ ks sks, pickCoords pm.symKeyCoords ks = some sks →
          isActive m.sem.constData pm.active (mid pm.mapId ks).trackedData →
          ∃ r, r ∈ st.msgs pm.ms ∧ r.tag = pm.srcTag ∧
            r.fdKey = (sks, (mid pm.mapId ks).trackedData) ∧ r.val = (mid pm.mapId ks).trackedVal := by
        unfold FDMapWrite.apply at hstep
        cases hkrs : evalKeyListOpt env1 wr.keyRefs with
        | none => rw [hkrs] at hstep; simp only [Option.some.injEq] at hstep; subst hstep; exact hcur
        | some tks =>
          rw [hkrs] at hstep; dsimp only [] at hstep
          by_cases hmeq : wr.mapId = pm.mapId
          · have hok := hall.1
            simp only [hmeq, ↓reduceIte] at hok
            cases hwk : wr.kind with
            | keepTracked mspec =>
              rw [hwk] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
              intro ks sks hpick hact
              by_cases hkeq : ks = tks
              · subst hkeq; simp only [hmeq, and_self, ↓reduceIte] at hact ⊢; exact hcur ks sks hpick hact
              · simp only [hkeq, and_false, ↓reduceIte] at hact ⊢; exact hcur ks sks hpick hact
            | copyFromMsg mi mspec =>
              rw [hwk] at hstep hok; dsimp only [] at hstep
              simp only [Bool.and_eq_true] at hok
              cases hm : env1.msgs[mi]? with
              | none => rw [hm] at hstep; simp only [Option.some.injEq] at hstep; subst hstep; exact hcur
              | some r =>
                rw [hm] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
                intro ks sks hpick hact
                by_cases hkeq : ks = tks
                · subst hkeq
                  simp only [hmeq, and_self, ↓reduceIte] at hact ⊢
                  have hbm : (m.ops.stepBranch b).msgBinders[mi]? = some pm.ms := by
                    cases hb : (m.ops.stepBranch b).msgBinders[mi]? with
                    | none => rw [hb] at hok; cases hok.1.1.2
                    | some ms' =>
                      rw [hb] at hok
                      have heq : ms' = pm.ms := of_decide_eq_true hok.1.1.2
                      exact congrArg some heq
                  have hm0 : env0.msgs[mi]? = some r := by rwa [← hmsgs_eq]
                  have hr_mem : r ∈ st.msgs pm.ms := bindMsgsOk_getElem st hbind hbm hm0
                  have ⟨r', hr', htag'⟩ := guardImpliesMsgTag_sound m.sem.constData m.sem.defaultData m.sem.constVal
                    m.sem.dataToInt m.sem.intToData m.sem.intRank
                    (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
                    st env0 mi pm.srcTag (m.ops.stepBranch b).preGuard hok.1.2 hpre
                  have hreq : r' = r := Option.some.inj (hr'.symm.trans hm0)
                  subst hreq
                  have hsf_ex := List.any_eq_true.mp hok.1.1.1
                  rcases hsf_ex with ⟨sf, hsf_mem, hsf_eq⟩
                  simp only [decide_eq_true_eq] at hsf_eq
                  rcases hsf_eq with ⟨hsf_ms, hsf_tag, hsf_ar⟩
                  have hr_len : r'.fdKey.1.length = pm.symKeyCoords.length := by
                    have har := hv.2.2.2.2 sf hsf_mem r' (hsf_ms.symm ▸ hr_mem) (htag'.trans hsf_tag.symm)
                    exact har.trans hsf_ar
                  cases hpk : pickKeyRefs pm.symKeyCoords wr.keyRefs with
                  | none => rw [hpk] at hok; cases hok.2
                  | some skrs =>
                    rw [hpk] at hok
                    have hall_idx := List.all_eq_true.mp hok.2
                    obtain ⟨sks', hsk_eval, hsk_pick⟩ := pickKeyRefs_sound pm.symKeyCoords wr.keyRefs ks skrs hkrs hpk
                    have hsk_eq : sks' = sks := Option.some.inj (hsk_pick.symm.trans hpick)
                    subst hsk_eq
                    have hskrs_len : skrs.length = pm.symKeyCoords.length := pickKeyRefs_length hpk
                    have hsks_len : sks'.length = skrs.length := evalKeyListOpt_length hsk_eval
                    have hlist_eq : ∀ (n : Nat) (l : List FDKeyRef) (vals : List (Key sizes)),
                        evalKeyListOpt env1 l = some vals →
                        (∀ idx, idx < l.length → l[idx]? = some (FDKeyRef.msgFDKey mi (n + idx))) →
                        (∀ idx, idx < l.length → r'.fdKey.1[n + idx]? = vals[idx]?) := by
                      intro n l
                      induction l generalizing n with
                      | nil => intro _ _ _ idx hlt; cases hlt
                      | cons a t ih =>
                        intro vals hev hpat idx hlt
                        simp only [evalKeyListOpt] at hev
                        cases ha : evalFDKeyRefOpt env1 a with
                        | none => rw [ha] at hev; cases hev
                        | some ka =>
                          cases ht : evalKeyListOpt env1 t with
                          | none => rw [ha, ht] at hev; cases hev
                          | some kt =>
                            rw [ha, ht] at hev; simp only [Option.some.injEq] at hev; subst hev
                            cases idx with
                            | zero =>
                              have ha0 := hpat 0 (Nat.zero_lt_succ _)
                              simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at ha0
                              subst ha0
                              simp only [evalFDKeyRefOpt, hm, Option.bind_some] at ha
                              exact ha
                            | succ j =>
                              have hpat' : ∀ i, i < t.length → t[i]? = some (FDKeyRef.msgFDKey mi ((n + 1) + i)) := by
                                intro i hi
                                have hp := hpat (i + 1) (Nat.succ_lt_succ hi)
                                simp only [List.getElem?_cons_succ] at hp
                                have hadd : n + (i + 1) = n + 1 + i := by omega
                                rwa [← hadd]
                              have hrec := ih (n + 1) kt ht hpat' j (Nat.lt_of_succ_lt_succ hlt)
                              have hadd : n + (j + 1) = n + 1 + j := by omega
                              rw [hadd]; exact hrec
                    have hpat0 : ∀ idx, idx < skrs.length → skrs[idx]? = some (FDKeyRef.msgFDKey mi (0 + idx)) := by
                      intro idx hlt
                      have hi := hall_idx idx (List.mem_range.mpr hlt)
                      cases hget : skrs[idx]? with
                      | none => rw [hget] at hi; cases hi
                      | some kr =>
                        rw [hget] at hi
                        have heq : kr = FDKeyRef.msgFDKey mi idx := of_decide_eq_true hi
                        simp only [Nat.zero_add, heq]
                    have hget_eq : ∀ idx, idx < skrs.length → r'.fdKey.1[idx]? = sks'[idx]? := by
                      intro idx hlt
                      have := hlist_eq 0 skrs sks' hsk_eval hpat0 idx hlt
                      simpa only [Nat.zero_add] using this
                    have hfk1 : r'.fdKey.1 = sks' := by
                      apply List.ext_getElem?
                      intro idx
                      by_cases hlt : idx < skrs.length
                      · exact hget_eq idx hlt
                      · have h1 : r'.fdKey.1[idx]? = none := List.getElem?_eq_none (by omega)
                        have h2 : sks'[idx]? = none := List.getElem?_eq_none (by omega)
                        exact h1.trans h2.symm
                    refine ⟨r', hr_mem, htag', ?_, rfl⟩
                    rcases r' with ⟨tg, ⟨fk1, fk2⟩, ek, mt, vl⟩
                    dsimp only [] at hfk1
                    rw [hfk1]
                · simp only [hkeq, and_false, ↓reduceIte] at hact ⊢; exact hcur ks sks hpick hact
            | constVal _ _ => rw [hwk] at hok; cases hok
            | general _ _ _ => rw [hwk] at hok; cases hok
          · have hneq : ∀ ks, ¬ (pm.mapId = wr.mapId ∧ ks = tks) := fun _ h => hmeq h.1.symm
            cases hwk : wr.kind with
            | constVal _ _ =>
              rw [hwk] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
              intro ks sks hpick hact; simp only [hneq ks, ↓reduceIte] at hact ⊢; exact hcur ks sks hpick hact
            | keepTracked _ =>
              rw [hwk] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
              intro ks sks hpick hact; simp only [hneq ks, ↓reduceIte] at hact ⊢; exact hcur ks sks hpick hact
            | copyFromMsg mi _ =>
              rw [hwk] at hstep; dsimp only [] at hstep
              cases hm : env1.msgs[mi]? with
              | none => rw [hm] at hstep; simp only [Option.some.injEq] at hstep; subst hstep; exact hcur
              | some _ =>
                rw [hm] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
                intro ks sks hpick hact; simp only [hneq ks, ↓reduceIte] at hact ⊢; exact hcur ks sks hpick hact
            | general _ ve _ =>
              rw [hwk] at hstep; dsimp only [] at hstep
              cases hv' : ve.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
                  m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env1 with
              | none => rw [hv'] at hstep; cases hstep
              | some _ =>
                rw [hv'] at hstep; simp only [Option.map_some, Option.some.injEq] at hstep; subst hstep
                intro ks sks hpick hact; simp only [hneq ks, ↓reduceIte] at hact ⊢; exact hcur ks sks hpick hact
      exact foldlM_mapWrites_provMap pm hv hbind hmsgs_eq hpre rest mid next hmid hall.2 hfold

theorem next_valid (st t : m.RState) (hv : m.valid st) (hn : m.rawConcrete.next st t) : m.valid t := by
  rcases hn with ⟨b, w, keys, subs, msList, hks, hbm, hpre, hmid, hpost, hcore, hmaps, hmsgs⟩
  have ⟨hOS_chk, hSF_chk, hPM_chk, hDT_chk, _⟩ := m.opsValid_parts.2.1 b
  let br := m.ops.stepBranch b
  let env0 := m.emptyEnv keys subs msList
  let env1 := evalExtremums m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
    (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env0 br.extremums
  have hpres := evalExtremums_preserves m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
    (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st br.extremums env0
  have hkl_eq : ∀ krs, evalKeyListOpt env1 krs = evalKeyListOpt env0 krs :=
    evalKeyListOpt_env_eq hpres.1 hpres.2.2.1
  have hmono : ∀ ms r, r ∈ st.msgs ms → r ∈ t.msgs ms := fun ms r hr =>
    m.msgStep_monotone (hmsgs ms) r hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. oneShotHolds
    intro os hos ks hmap_next r hr htag heq
    have hchk := hOS_chk os hos
    simp only [checkStepOneShot, Bool.and_eq_true] at hchk
    have ⟨hmap_old, hno_wr⟩ := m.foldlM_mapWrites_oneShot os.mapId os.freshValId br.mapWrites st.maps t.maps hchk.1 hmaps ks hmap_next
    have hstep_ms := hmsgs os.ms
    cases hms : br.msgSteps os.ms with
    | keep =>
      rw [hms] at hstep_ms; simp only [FDMsgStep.eval, Option.some.injEq] at hstep_ms
      rw [← hstep_ms] at hr
      exact hv.1 os hos ks hmap_old r hr htag heq
    | insert tag ksSpec eks mspec valSrc =>
      rw [hms] at hstep_ms hchk
      simp only [FDMsgStep.eval] at hstep_ms
      cases heks : evalKeyListOpt env1 eks with
      | none =>
        rw [heks] at hstep_ms; dsimp only [] at hstep_ms; simp only [Option.some.injEq] at hstep_ms
        rw [← hstep_ms] at hr; exact hv.1 os hos ks hmap_old r hr htag heq
      | some ex =>
        rw [heks] at hstep_ms; dsimp only [] at hstep_ms
        by_cases hteq : tag = os.srcTag
        · subst hteq
          simp only [↓reduceIte] at hchk
          cases valSrc with
          | expr vexpr =>
            cases hfk : evalFDKeySpecOpt m.sem.constData m.sem.defaultData (m.sem.stepData b st.core w) st env1 ksSpec with
            | none =>
              rw [hfk] at hstep_ms; dsimp only [] at hstep_ms; simp only [Option.some.injEq] at hstep_ms
              rw [← hstep_ms] at hr; exact hv.1 os hos ks hmap_old r hr htag heq
            | some fk =>
              rw [hfk] at hstep_ms; dsimp only [] at hstep_ms
              cases hv_eval : vexpr.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
                  m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env1 with
              | none => rw [hv_eval] at hstep_ms; cases hstep_ms
              | some v =>
                rw [hv_eval] at hstep_ms; simp only [Option.map_some, Option.some.injEq] at hstep_ms
                rw [← hstep_ms, FinSet.mem_insert] at hr
                rcases hr with rfl | hold
                · unfold evalFDKeySpecOpt at hfk
                  cases hsk : evalKeyListOpt env1 ksSpec.symKeys with
                  | none => rw [hsk] at hfk; cases hfk
                  | some sks =>
                    rw [hsk] at hfk; simp only [Option.map_some, Option.some.injEq] at hfk
                    rw [← hfk, Prod.mk.injEq] at heq
                    rcases heq with ⟨hsk_eq, hdk_eq⟩
                    subst hsk_eq
                    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hchk
                    rcases hchk.2 with (hneq_mid | ⟨hemp, hneq_pre⟩) | ⟨wr, hwr_mem, ⟨hwm, hwk⟩, hwr_kind⟩
                    · exact dataListNeqConsts_sound m.sem.constData m.sem.constData_inj m.sem.defaultData m.sem.constVal
                        m.sem.dataToInt m.sem.intToData m.sem.intRank
                        (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
                        st env1 ksSpec.dataKeys os.fixedDataIds br.midGuard hneq_mid hmid hdk_eq
                    · have henv_eq : env1 = env0 := by
                        have hnil : br.extremums = [] := List.isEmpty_iff.mp hemp
                        simp only [env1, hnil, evalExtremums]
                      rw [henv_eq] at hdk_eq
                      exact dataListNeqConsts_sound m.sem.constData m.sem.constData_inj m.sem.defaultData m.sem.constVal
                        m.sem.dataToInt m.sem.intToData m.sem.intRank
                        (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
                        st env0 ksSpec.dataKeys os.fixedDataIds br.preGuard hneq_pre hpre hdk_eq
                    · cases hwkd : wr.kind with
                      | constVal cid _ =>
                        rw [hwkd] at hwr_kind
                        have hcid : cid ≠ os.freshValId := of_decide_eq_true hwr_kind
                        have hbad := hno_wr wr hwr_mem hwm (by rw [hwkd]; exact hcid)
                        rw [hwk] at hbad
                        exact hbad hsk
                      | _ => rw [hwkd] at hwr_kind; cases hwr_kind
                · exact hv.1 os hos ks hmap_old r hold htag heq
          | fromMapSlot _ _ => cases hchk.2
          | fromMsg _ => cases hchk.2
        · cases valSrc with
          | expr vexpr =>
            cases hfk : evalFDKeySpecOpt m.sem.constData m.sem.defaultData (m.sem.stepData b st.core w) st env1 ksSpec with
            | none => rw [hfk] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; rw [← hstep_ms] at hr; exact hv.1 os hos ks hmap_old r hr htag heq
            | some fk =>
              rw [hfk] at hstep_ms; dsimp only [] at hstep_ms
              cases hv_eval : vexpr.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
                  m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env1 with
              | none => rw [hv_eval] at hstep_ms; cases hstep_ms
              | some v =>
                rw [hv_eval] at hstep_ms; simp only [Option.map_some, Option.some.injEq] at hstep_ms
                rw [← hstep_ms, FinSet.mem_insert] at hr
                rcases hr with rfl | hold
                · exact absurd htag hteq
                · exact hv.1 os hos ks hmap_old r hold htag heq
          | fromMapSlot mid krs =>
            dsimp only [] at hstep_ms
            cases hsk : evalKeyListOpt env1 ksSpec.symKeys with
            | none => rw [hsk] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; rw [← hstep_ms] at hr; exact hv.1 os hos ks hmap_old r hr htag heq
            | some sks =>
              cases hm : evalKeyListOpt env1 krs with
              | none => rw [hsk, hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; rw [← hstep_ms] at hr; exact hv.1 os hos ks hmap_old r hr htag heq
              | some mks =>
                rw [hsk, hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms
                rw [← hstep_ms, FinSet.mem_insert] at hr
                rcases hr with rfl | hold
                · exact absurd htag hteq
                · exact hv.1 os hos ks hmap_old r hold htag heq
          | fromMsg mi =>
            dsimp only [] at hstep_ms
            cases hm : env1.msgs[mi]? with
            | none => rw [hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; rw [← hstep_ms] at hr; exact hv.1 os hos ks hmap_old r hr htag heq
            | some rm =>
              rw [hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms
              rw [← hstep_ms, FinSet.mem_insert] at hr
              rcases hr with rfl | hold
              · exact absurd htag hteq
              · exact hv.1 os hos ks hmap_old r hold htag heq
  · -- 2. msgKeyedUniformVal for sources
    intro sf hsf r1 r2 h1 h2 ht1 ht2 hact hfk_eq
    have hchk := hSF_chk sf hsf
    unfold checkStepSource at hchk
    have hstep_ms := hmsgs sf.ms
    cases hms : br.msgSteps sf.ms with
    | keep =>
      rw [hms] at hstep_ms; simp only [FDMsgStep.eval, Option.some.injEq] at hstep_ms
      rw [← hstep_ms] at h1 h2
      exact hv.2.1 sf hsf r1 r2 h1 h2 ht1 ht2 hact hfk_eq
    | insert tag ksSpec eks mspec valSrc =>
      rw [hms] at hstep_ms hchk
      simp only [FDMsgStep.eval] at hstep_ms
      cases heks : evalKeyListOpt env1 eks with
      | none =>
        rw [heks] at hstep_ms; dsimp only [] at hstep_ms; simp only [Option.some.injEq] at hstep_ms
        rw [← hstep_ms] at h1 h2; exact hv.2.1 sf hsf r1 r2 h1 h2 ht1 ht2 hact hfk_eq
      | some ex =>
        rw [heks] at hstep_ms; dsimp only [] at hstep_ms
        by_cases hteq : tag = sf.srcTag
        · subst hteq
          simp only [checkStepSource, ↓reduceIte, Bool.and_eq_true] at hchk
          cases valSrc with
          | expr vexpr =>
            cases hfk : evalFDKeySpecOpt m.sem.constData m.sem.defaultData (m.sem.stepData b st.core w) st env1 ksSpec with
            | none =>
              rw [hfk] at hstep_ms; dsimp only [] at hstep_ms; simp only [Option.some.injEq] at hstep_ms
              rw [← hstep_ms] at h1 h2; exact hv.2.1 sf hsf r1 r2 h1 h2 ht1 ht2 hact hfk_eq
            | some fk =>
              rw [hfk] at hstep_ms; dsimp only [] at hstep_ms
              cases hv_eval : vexpr.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
                  m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env1 with
              | none => rw [hv_eval] at hstep_ms; cases hstep_ms
              | some v =>
                rw [hv_eval] at hstep_ms; simp only [Option.map_some, Option.some.injEq] at hstep_ms
                rw [← hstep_ms, FinSet.mem_insert] at h1 h2
                -- Helper: any old message `ro ∈ st.msgs sf.ms` with `ro.tag = sf.srcTag` and `ro.fdKey = fk` must have `ro.val = v`.
                have hold_vs_new : ∀ ro, ro ∈ st.msgs sf.ms → ro.tag = sf.srcTag → ro.fdKey = fk → ro.val = v := by
                  intro ro hro hro_tag hro_fk
                  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hchk
                  rcases hchk.2 with ((habs_mid | ⟨hemp, habs_pre⟩) | hagree) | ⟨os, hos_mem, ⟨hos_ms, hos_tag, hos_dk⟩, hos_g⟩
                  · exact absurd hro_fk (guardImpliesKeyAbsent_sound m.sem.constData m.sem.defaultData m.sem.constVal
                      m.sem.dataToInt m.sem.intToData m.sem.intRank
                      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
                      st env1 sf.ms sf.srcTag ksSpec br.midGuard habs_mid hmid fk hfk ro hro hro_tag)
                  · have henv_eq : env1 = env0 := by
                      have hnil : br.extremums = [] := List.isEmpty_iff.mp hemp
                      simp only [env1, hnil, evalExtremums]
                    rw [henv_eq] at hfk
                    exact absurd hro_fk (guardImpliesKeyAbsent_sound m.sem.constData m.sem.defaultData m.sem.constVal
                      m.sem.dataToInt m.sem.intToData m.sem.intRank
                      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
                      st env0 sf.ms sf.srcTag ksSpec br.preGuard habs_pre hpre fk hfk ro hro hro_tag)
                  · cases vexpr with
                    | pure vs =>
                      simp only [FDChoiceExpr.eval, Option.some.injEq] at hv_eval
                      subst hv_eval
                      simp only [Bool.or_eq_true, Bool.and_eq_true] at hagree
                      rcases hagree with hag_mid | ⟨hemp, hag_pre⟩
                      · exact guardImpliesKeyAgree_sound m.sem.constData m.sem.defaultData m.sem.constVal
                          m.sem.dataToInt m.sem.intToData m.sem.intRank
                          (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
                          st env1 sf.ms sf.srcTag ksSpec vs br.midGuard hag_mid hmid fk hfk ro hro hro_tag hro_fk
                      · have henv_eq : env1 = env0 := by
                          have hnil : br.extremums = [] := List.isEmpty_iff.mp hemp
                          simp only [env1, hnil, evalExtremums]
                        rw [henv_eq] at hfk ⊢
                        exact guardImpliesKeyAgree_sound m.sem.constData m.sem.defaultData m.sem.constVal
                          m.sem.dataToInt m.sem.intToData m.sem.intRank
                          (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
                          st env0 sf.ms sf.srcTag ksSpec vs br.preGuard hag_pre hpre fk hfk ro hro hro_tag hro_fk
                    | _ => cases hagree
                  · have hmap_fresh : ∃ ks, evalKeyListOpt env1 ksSpec.symKeys = some ks ∧ (st.maps os.mapId ks).trackedVal = m.sem.constVal os.freshValId := by
                      rcases hos_g with hg_pre | hg_mid
                      · obtain ⟨ks, hks0, hmv⟩ := guardImpliesMapConst_sound m.sem.constData m.sem.defaultData m.sem.constVal
                          m.sem.dataToInt m.sem.intToData m.sem.intRank
                          (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
                          st env0 os.mapId ksSpec.symKeys os.freshValId br.preGuard hg_pre hpre
                        exact ⟨ks, (hkl_eq ksSpec.symKeys).trans hks0, hmv⟩
                      · exact guardImpliesMapConst_sound m.sem.constData m.sem.defaultData m.sem.constVal
                          m.sem.dataToInt m.sem.intToData m.sem.intRank
                          (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
                          st env1 os.mapId ksSpec.symKeys os.freshValId br.midGuard hg_mid hmid
                    obtain ⟨ks, hks_ev, hmv⟩ := hmap_fresh
                    have hfk_val : fk = (ks, os.fixedDataIds.map m.sem.constData) := by
                      unfold evalFDKeySpecOpt at hfk
                      rw [hks_ev, hos_dk] at hfk
                      simp only [Option.map_some, Option.some.injEq, List.map_map] at hfk
                      rw [← hfk]
                      rfl
                    have hcontra := hv.1 os hos_mem ks hmv ro (hos_ms.symm ▸ hro) (hro_tag.trans hos_tag.symm)
                    exact absurd (hro_fk.trans hfk_val) hcontra
                rcases h1 with rfl | h1o <;> rcases h2 with rfl | h2o
                · rfl
                · exact (hold_vs_new r2 h2o ht2 hfk_eq.symm).symm
                · exact hold_vs_new r1 h1o ht1 hfk_eq
                · exact hv.2.1 sf hsf r1 r2 h1o h2o ht1 ht2 hact hfk_eq
          | fromMapSlot _ _ => cases hchk.2
          | fromMsg _ => cases hchk.2
        · -- Inserted tag ≠ sf.srcTag
          have hnot : ∀ r, r ∈ t.msgs sf.ms → r.tag = sf.srcTag → r ∈ st.msgs sf.ms := by
            intro r hr hrt
            cases valSrc with
            | expr vexpr =>
              cases hfk : evalFDKeySpecOpt m.sem.constData m.sem.defaultData (m.sem.stepData b st.core w) st env1 ksSpec with
              | none => rw [hfk] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; exact hstep_ms ▸ hr
              | some fk =>
                rw [hfk] at hstep_ms; dsimp only [] at hstep_ms
                cases hv_eval : vexpr.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
                    m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env1 with
                | none => rw [hv_eval] at hstep_ms; cases hstep_ms
                | some v =>
                  rw [hv_eval] at hstep_ms; simp only [Option.map_some, Option.some.injEq] at hstep_ms
                  rw [← hstep_ms, FinSet.mem_insert] at hr
                  rcases hr with rfl | ho
                  · exact absurd hrt hteq
                  · exact ho
            | fromMapSlot mid krs =>
              dsimp only [] at hstep_ms
              cases hsk : evalKeyListOpt env1 ksSpec.symKeys with
              | none => rw [hsk] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; exact hstep_ms ▸ hr
              | some sks =>
                cases hm : evalKeyListOpt env1 krs with
                | none => rw [hsk, hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; exact hstep_ms ▸ hr
                | some mks =>
                  rw [hsk, hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms
                  rw [← hstep_ms, FinSet.mem_insert] at hr
                  rcases hr with rfl | ho
                  · exact absurd hrt hteq
                  · exact ho
            | fromMsg mi =>
              dsimp only [] at hstep_ms
              cases hm : env1.msgs[mi]? with
              | none => rw [hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; exact hstep_ms ▸ hr
              | some rm =>
                rw [hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms
                rw [← hstep_ms, FinSet.mem_insert] at hr
                rcases hr with rfl | ho
                · exact absurd hrt hteq
                · exact ho
          exact hv.2.1 sf hsf r1 r2 (hnot r1 h1 ht1) (hnot r2 h2 ht2) ht1 ht2 hact hfk_eq
  · -- 3. provMapHolds
    intro pm hpm ks sks hpick hact
    have hchk := hPM_chk pm hpm
    obtain ⟨r, hr, htag, hfk, hval⟩ :=
      m.foldlM_mapWrites_provMap pm hv hbm hpres.2.2.1 hpre br.mapWrites st.maps t.maps (hv.2.2.1 pm hpm) hchk hmaps ks sks hpick hact
    exact ⟨r, hmono pm.ms r hr, htag, hfk, hval⟩
  · -- 4. derivedTagHolds
    intro dt hdt r hr htag hact
    have hchk := hDT_chk dt hdt
    unfold checkStepDerived at hchk
    have hstep_ms := hmsgs dt.ms
    cases hms : br.msgSteps dt.ms with
    | keep =>
      rw [hms] at hstep_ms; simp only [FDMsgStep.eval, Option.some.injEq] at hstep_ms
      rw [← hstep_ms] at hr
      obtain ⟨r0, hr0, ht0, hfk0, hv0⟩ := hv.2.2.2.1 dt hdt r hr htag hact
      exact ⟨r0, hmono dt.ms r0 hr0, ht0, hfk0, hv0⟩
    | insert tag ksSpec eks mspec valSrc =>
      rw [hms] at hstep_ms hchk
      simp only [FDMsgStep.eval] at hstep_ms
      cases heks : evalKeyListOpt env1 eks with
      | none =>
        rw [heks] at hstep_ms; dsimp only [] at hstep_ms; simp only [Option.some.injEq] at hstep_ms
        rw [← hstep_ms] at hr
        obtain ⟨r0, hr0, ht0, hfk0, hv0⟩ := hv.2.2.2.1 dt hdt r hr htag hact
        exact ⟨r0, hmono dt.ms r0 hr0, ht0, hfk0, hv0⟩
      | some ex =>
        rw [heks] at hstep_ms; dsimp only [] at hstep_ms
        by_cases hteq : tag = dt.dstTag
        · subst hteq
          simp only [↓reduceIte] at hchk
          cases valSrc with
          | expr _ => cases hchk
          | fromMapSlot mid krs =>
            dsimp only [] at hstep_ms
            cases hsk : evalKeyListOpt env1 ksSpec.symKeys with
            | none =>
              rw [hsk] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; rw [← hstep_ms] at hr
              obtain ⟨r0, hr0, ht0, hfk0, hv0⟩ := hv.2.2.2.1 dt hdt r hr htag hact
              exact ⟨r0, hmono dt.ms r0 hr0, ht0, hfk0, hv0⟩
            | some sks =>
              cases hm : evalKeyListOpt env1 krs with
              | none =>
                rw [hsk, hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; rw [← hstep_ms] at hr
                obtain ⟨r0, hr0, ht0, hfk0, hv0⟩ := hv.2.2.2.1 dt hdt r hr htag hact
                exact ⟨r0, hmono dt.ms r0 hr0, ht0, hfk0, hv0⟩
              | some mks =>
                rw [hsk, hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms
                rw [← hstep_ms, FinSet.mem_insert] at hr
                rcases hr with rfl | hold
                · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
                  rcases hchk with ⟨pm, hpm_mem, ⟨hpm_id, hpm_ms, hpm_src, hpm_act⟩, hpk⟩
                  obtain ⟨sks', hsk_ev, hsk_pk⟩ := pickKeyRefs_sound pm.symKeyCoords krs mks ksSpec.symKeys hm hpk
                  have hsk_eq : sks' = sks := Option.some.inj (hsk_ev.symm.trans hsk)
                  subst hsk_eq
                  have hact_pm : isActive m.sem.constData pm.active (st.maps pm.mapId mks).trackedData := by
                    rw [hpm_id, hpm_act]; exact hact
                  obtain ⟨r0, hr0, ht0, hfk0, hv0⟩ := hv.2.2.1 pm hpm_mem mks sks' hsk_pk hact_pm
                  rw [hpm_id] at hfk0 hv0
                  rw [hpm_ms] at hr0
                  rw [hpm_src] at ht0
                  exact ⟨r0, hmono dt.ms r0 hr0, ht0, hfk0, hv0⟩
                · obtain ⟨r0, hr0, ht0, hfk0, hv0⟩ := hv.2.2.2.1 dt hdt r hold htag hact
                  exact ⟨r0, hmono dt.ms r0 hr0, ht0, hfk0, hv0⟩
          | fromMsg mi =>
            dsimp only [] at hstep_ms
            cases hm : env1.msgs[mi]? with
            | none =>
              rw [hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; rw [← hstep_ms] at hr
              obtain ⟨r0, hr0, ht0, hfk0, hv0⟩ := hv.2.2.2.1 dt hdt r hr htag hact
              exact ⟨r0, hmono dt.ms r0 hr0, ht0, hfk0, hv0⟩
            | some rm =>
              rw [hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms
              rw [← hstep_ms, FinSet.mem_insert] at hr
              rcases hr with rfl | hold
              · simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hchk
                have hbm_ms : br.msgBinders[mi]? = some dt.ms := by
                  cases hb : br.msgBinders[mi]? with
                  | none => rw [hb] at hchk; cases hchk.1
                  | some ms' =>
                    rw [hb] at hchk
                    exact congrArg some (of_decide_eq_true hchk.1)
                have hm0 : env0.msgs[mi]? = some rm := by rwa [← hpres.2.2.1]
                have hrm_mem : rm ∈ st.msgs dt.ms := bindMsgsOk_getElem st hbm hbm_ms hm0
                rcases hchk.2 with hsrc_g | ⟨dt2, hdt2_mem, ⟨h2_ms, h2_src, h2_act⟩, h2_g⟩
                · have ⟨r', hr', htag'⟩ := guardImpliesMsgTag_sound m.sem.constData m.sem.defaultData m.sem.constVal
                    m.sem.dataToInt m.sem.intToData m.sem.intRank
                    (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
                    st env0 mi dt.srcTag br.preGuard hsrc_g hpre
                  have hreq : r' = rm := Option.some.inj (hr'.symm.trans hm0)
                  subst hreq
                  exact ⟨r', hmono dt.ms r' hrm_mem, htag', rfl, rfl⟩
                · have ⟨r', hr', htag'⟩ := guardImpliesMsgTag_sound m.sem.constData m.sem.defaultData m.sem.constVal
                    m.sem.dataToInt m.sem.intToData m.sem.intRank
                    (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
                    st env0 mi dt2.dstTag br.preGuard h2_g hpre
                  have hreq : r' = rm := Option.some.inj (hr'.symm.trans hm0)
                  subst hreq
                  obtain ⟨r0, hr0, ht0, hfk0, hv0⟩ := hv.2.2.2.1 dt2 hdt2_mem r' (h2_ms.symm ▸ hrm_mem) htag' (h2_act.symm ▸ hact)
                  rw [h2_ms] at hr0
                  rw [h2_src] at ht0
                  exact ⟨r0, hmono dt.ms r0 hr0, ht0, hfk0, hv0⟩
              · obtain ⟨r0, hr0, ht0, hfk0, hv0⟩ := hv.2.2.2.1 dt hdt r hold htag hact
                exact ⟨r0, hmono dt.ms r0 hr0, ht0, hfk0, hv0⟩
        · have hold : r ∈ st.msgs dt.ms := by
            cases valSrc with
            | expr vexpr =>
              cases hfk : evalFDKeySpecOpt m.sem.constData m.sem.defaultData (m.sem.stepData b st.core w) st env1 ksSpec with
              | none => rw [hfk] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; exact hstep_ms ▸ hr
              | some fk =>
                rw [hfk] at hstep_ms; dsimp only [] at hstep_ms
                cases hv_eval : vexpr.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
                    m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env1 with
                | none => rw [hv_eval] at hstep_ms; cases hstep_ms
                | some v =>
                  rw [hv_eval] at hstep_ms; simp only [Option.map_some, Option.some.injEq] at hstep_ms
                  rw [← hstep_ms, FinSet.mem_insert] at hr
                  rcases hr with rfl | ho
                  · exact absurd htag hteq
                  · exact ho
            | fromMapSlot mid krs =>
              dsimp only [] at hstep_ms
              cases hsk : evalKeyListOpt env1 ksSpec.symKeys with
              | none => rw [hsk] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; exact hstep_ms ▸ hr
              | some sks =>
                cases hm : evalKeyListOpt env1 krs with
                | none => rw [hsk, hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; exact hstep_ms ▸ hr
                | some mks =>
                  rw [hsk, hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms
                  rw [← hstep_ms, FinSet.mem_insert] at hr
                  rcases hr with rfl | ho
                  · exact absurd htag hteq
                  · exact ho
            | fromMsg mi =>
              dsimp only [] at hstep_ms
              cases hm : env1.msgs[mi]? with
              | none => rw [hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; exact hstep_ms ▸ hr
              | some rm =>
                rw [hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms
                rw [← hstep_ms, FinSet.mem_insert] at hr
                rcases hr with rfl | ho
                · exact absurd htag hteq
                · exact ho
          obtain ⟨r0, hr0, ht0, hfk0, hv0⟩ := hv.2.2.2.1 dt hdt r hold htag hact
          exact ⟨r0, hmono dt.ms r0 hr0, ht0, hfk0, hv0⟩
  · -- 5. tagSymArityHolds for sources
    intro sf hsf r hr htag
    have hchk := hSF_chk sf hsf
    unfold checkStepSource at hchk
    have hstep_ms := hmsgs sf.ms
    cases hms : br.msgSteps sf.ms with
    | keep =>
      rw [hms] at hstep_ms; simp only [FDMsgStep.eval, Option.some.injEq] at hstep_ms
      exact hv.2.2.2.2 sf hsf r (hstep_ms ▸ hr) htag
    | insert tag ksSpec eks mspec valSrc =>
      rw [hms] at hstep_ms hchk
      simp only [FDMsgStep.eval] at hstep_ms
      cases heks : evalKeyListOpt env1 eks with
      | none =>
        rw [heks] at hstep_ms; dsimp only [] at hstep_ms; simp only [Option.some.injEq] at hstep_ms
        exact hv.2.2.2.2 sf hsf r (hstep_ms ▸ hr) htag
      | some ex =>
        rw [heks] at hstep_ms; dsimp only [] at hstep_ms
        by_cases hteq : tag = sf.srcTag
        · subst hteq
          simp only [checkStepSource, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
          cases valSrc with
          | expr vexpr =>
            cases hfk : evalFDKeySpecOpt m.sem.constData m.sem.defaultData (m.sem.stepData b st.core w) st env1 ksSpec with
            | none => rw [hfk] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; exact hv.2.2.2.2 sf hsf r (hstep_ms ▸ hr) htag
            | some fk =>
              rw [hfk] at hstep_ms; dsimp only [] at hstep_ms
              cases hv_eval : vexpr.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
                  m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env1 with
              | none => rw [hv_eval] at hstep_ms; cases hstep_ms
              | some v =>
                rw [hv_eval] at hstep_ms; simp only [Option.map_some, Option.some.injEq] at hstep_ms
                rw [← hstep_ms, FinSet.mem_insert] at hr
                rcases hr with rfl | hold
                · unfold evalFDKeySpecOpt at hfk
                  cases hsk : evalKeyListOpt env1 ksSpec.symKeys with
                  | none => rw [hsk] at hfk; cases hfk
                  | some sks =>
                    rw [hsk] at hfk; simp only [Option.map_some, Option.some.injEq] at hfk
                    rw [← hfk]
                    exact (evalKeyListOpt_length hsk).trans hchk.1
                · exact hv.2.2.2.2 sf hsf r hold htag
          | fromMapSlot _ _ => cases hchk.2
          | fromMsg _ => cases hchk.2
        · cases valSrc with
          | expr vexpr =>
            cases hfk : evalFDKeySpecOpt m.sem.constData m.sem.defaultData (m.sem.stepData b st.core w) st env1 ksSpec with
            | none => rw [hfk] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; exact hv.2.2.2.2 sf hsf r (hstep_ms ▸ hr) htag
            | some fk =>
              rw [hfk] at hstep_ms; dsimp only [] at hstep_ms
              cases hv_eval : vexpr.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
                  m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env1 with
              | none => rw [hv_eval] at hstep_ms; cases hstep_ms
              | some v =>
                rw [hv_eval] at hstep_ms; simp only [Option.map_some, Option.some.injEq] at hstep_ms
                rw [← hstep_ms, FinSet.mem_insert] at hr
                rcases hr with rfl | hold
                · exact absurd htag hteq
                · exact hv.2.2.2.2 sf hsf r hold htag
          | fromMapSlot mid krs =>
            dsimp only [] at hstep_ms
            cases hsk : evalKeyListOpt env1 ksSpec.symKeys with
            | none => rw [hsk] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; exact hv.2.2.2.2 sf hsf r (hstep_ms ▸ hr) htag
            | some sks =>
              cases hm : evalKeyListOpt env1 krs with
              | none => rw [hsk, hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; exact hv.2.2.2.2 sf hsf r (hstep_ms ▸ hr) htag
              | some mks =>
                rw [hsk, hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms
                rw [← hstep_ms, FinSet.mem_insert] at hr
                rcases hr with rfl | hold
                · exact absurd htag hteq
                · exact hv.2.2.2.2 sf hsf r hold htag
          | fromMsg mi =>
            dsimp only [] at hstep_ms
            cases hm : env1.msgs[mi]? with
            | none => rw [hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms; exact hv.2.2.2.2 sf hsf r (hstep_ms ▸ hr) htag
            | some rm =>
              rw [hm] at hstep_ms; simp only [Option.some.injEq] at hstep_ms
              rw [← hstep_ms, FinSet.mem_insert] at hr
              rcases hr with rfl | hold
              · exact absurd htag hteq
              · exact hv.2.2.2.2 sf hsf r hold htag

-- Equivariance of map writes, message steps, transitions, errors, and observations.
private def renameMaps {M : Type} {d : Nat} {sizes : Fin d → Nat} {Meta D V : Type}
    (p : GroupPerm sizes) (mp : M → List (Key sizes) → MapEntry Meta D V) :
    M → List (Key sizes) → MapEntry Meta D V :=
  fun m ks => mp m (ks.map p.invFun)

private theorem FDMapWrite_apply_equivariant {b : B} {w : W} (p : GroupPerm sizes)
    (st : m.RState) (hv : m.valid st) (env : FDEnv sizes Meta D V)
    (neqs : List (FDDataRef M × Nat))
    (hneqs : ∀ item ∈ neqs, item.1.isValFree = true ∧
      evalFDDataRef m.sem.constData m.sem.defaultData (m.sem.stepData b st.core w) st env item.1 ≠ m.sem.constData item.2)
    (cur : M → List (Key sizes) → MapEntry Meta D V) (wr : FDMapWrite d M MS)
    (hok : (match wr.kind with | .general _ ve _ => checkChoiceExprJustified m.ops.inv neqs ve | _ => true) = true) :
    FDMapWrite.apply m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
      (m.sem.stepMeta b st.core w) (renameFDState p st) (renameFDEnv p env) (renameMaps p cur) wr =
    (FDMapWrite.apply m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
      (m.sem.stepMeta b st.core w) st env cur wr).map (renameMaps p) := by
  unfold FDMapWrite.apply
  rw [evalKeyListOpt_rename]
  cases hk : evalKeyListOpt env wr.keyRefs with
  | none => rfl
  | some tks =>
    simp only [Option.map_some]
    have hkey_iff : ∀ ks : List (Key sizes), ks = tks.map p.toFun ↔ ks.map p.invFun = tks := fun ks => by
      constructor
      · intro h; rw [h, map_inv_toFun]
      · intro h; rw [← h, map_toFun_inv]
    cases hwk : wr.kind with
    | constVal cid mspec =>
      simp only [Option.map_some, Option.some.injEq]
      funext mp ks
      simp only [renameMaps, evalFDLeafSpec_rename, map_inv_toFun, hkey_iff]
    | keepTracked mspec =>
      simp only [Option.map_some, Option.some.injEq]
      funext mp ks
      simp only [renameMaps, evalFDLeafSpec_rename, map_inv_toFun, hkey_iff]
    | copyFromMsg mi mspec =>
      dsimp only []
      have hget : (renameFDEnv p env).msgs[mi]? = (env.msgs[mi]?).map (renameMsgRec p) := by
        simp only [renameFDEnv, List.getElem?_map]
      rw [hget]
      cases hm : env.msgs[mi]? with
      | none => rfl
      | some r =>
        simp only [Option.map_some, Option.some.injEq]
        funext mp ks
        simp only [renameMaps, evalFDLeafSpec_rename, renameMsgRec, renameFDKey, hkey_iff]
    | general drs ve mspec =>
      dsimp only []
      rw [hwk] at hok
      rw [FDChoiceExpr.equivariant p m.sem.constData m.sem.constData_inj m.sem.defaultData m.sem.constVal
        m.sem.dataToInt m.sem.intToData m.sem.intRank m.sem.recRank
        (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
        m.ops.inv st hv ve env neqs hneqs hok]
      cases ve.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
          m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env with
      | none => rfl
      | some v =>
        simp only [Option.map_some, Option.some.injEq]
        have hdrs : drs.map (evalFDDataRef m.sem.constData m.sem.defaultData (m.sem.stepData b st.core w)
            (renameFDState p st) (renameFDEnv p env)) =
            drs.map (evalFDDataRef m.sem.constData m.sem.defaultData (m.sem.stepData b st.core w) st env) := by
          apply List.map_congr_left
          intro dr _
          exact evalFDDataRef_rename p m.sem.constData m.sem.defaultData (m.sem.stepData b st.core w) st env dr
        funext mp ks
        simp only [renameMaps, evalFDLeafSpec_rename, hdrs, hkey_iff]

private theorem foldlM_mapWrites_equivariant {b : B} {w : W} (p : GroupPerm sizes)
    (st : m.RState) (hv : m.valid st) (env : FDEnv sizes Meta D V)
    (neqs : List (FDDataRef M × Nat))
    (hneqs : ∀ item ∈ neqs, item.1.isValFree = true ∧
      evalFDDataRef m.sem.constData m.sem.defaultData (m.sem.stepData b st.core w) st env item.1 ≠ m.sem.constData item.2) :
    ∀ (writes : List (FDMapWrite d M MS)) (cur : M → List (Key sizes) → MapEntry Meta D V),
      writes.all (fun wr => match wr.kind with | .general _ ve _ => checkChoiceExprJustified m.ops.inv neqs ve | _ => true) = true →
      writes.foldlM (FDMapWrite.apply m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
        m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
        (m.sem.stepMeta b st.core w) (renameFDState p st) (renameFDEnv p env)) (renameMaps p cur) =
      (writes.foldlM (FDMapWrite.apply m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
        m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
        (m.sem.stepMeta b st.core w) st env) cur).map (renameMaps p)
  | [], _ => fun _ => rfl
  | wr :: rest, cur => fun hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [List.foldlM_cons, bind, Option.bind_eq_bind]
    rw [m.FDMapWrite_apply_equivariant p st hv env neqs hneqs cur wr hall.1]
    cases FDMapWrite.apply m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
        m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
        (m.sem.stepMeta b st.core w) st env cur wr with
    | none => rfl
    | some mid =>
      simp only [Option.map_some, Option.bind_some]
      exact foldlM_mapWrites_equivariant p st hv env neqs hneqs rest mid hall.2

private theorem FDMsgStep_eval_equivariant {b : B} {w : W} (p : GroupPerm sizes)
    (st : m.RState) (hv : m.valid st) (env : FDEnv sizes Meta D V) (ms : MS)
    (neqs : List (FDDataRef M × Nat))
    (hneqs : ∀ item ∈ neqs, item.1.isValFree = true ∧
      evalFDDataRef m.sem.constData m.sem.defaultData (m.sem.stepData b st.core w) st env item.1 ≠ m.sem.constData item.2)
    (step : FDMsgStep d M MS)
    (hok : (match step with | .keep => true | .insert _ _ _ _ valSrc => match valSrc with | .expr ve => checkChoiceExprJustified m.ops.inv neqs ve | _ => true) = true) :
    step.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
      (m.sem.stepMeta b st.core w) (renameFDState p st) (renameFDEnv p env) ms =
    (step.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
      (m.sem.stepMeta b st.core w) st env ms).map (FinSet.map (renameMsgRec p)) := by
  cases step with
  | keep => rfl
  | insert tag ks eks mspec valSrc =>
    simp only [FDMsgStep.eval, evalFDLeafSpec_rename, evalKeyListOpt_rename]
    cases heks : evalKeyListOpt env eks with
    | none => rfl
    | some ex =>
      simp only [Option.map_some]
      cases valSrc with
      | expr ve =>
        dsimp only []
        rw [evalFDKeySpecOpt_rename]
        cases hfk : evalFDKeySpecOpt m.sem.constData m.sem.defaultData (m.sem.stepData b st.core w) st env ks with
        | none => rfl
        | some fk =>
          simp only [Option.map_some]
          rw [FDChoiceExpr.equivariant p m.sem.constData m.sem.constData_inj m.sem.defaultData m.sem.constVal
            m.sem.dataToInt m.sem.intToData m.sem.intRank m.sem.recRank
            (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
            m.ops.inv st hv ve env neqs hneqs hok]
          cases ve.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
              m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env with
          | none => rfl
          | some v =>
            simp only [Option.map_some, Option.some.injEq, renameFDState, FinSet.map_insert, renameMsgRec]
      | fromMapSlot mid krs =>
        dsimp only []
        cases hsk : evalKeyListOpt env ks.symKeys with
        | none => rfl
        | some sks =>
          cases hm : evalKeyListOpt env krs with
          | none => rfl
          | some mks =>
            simp only [Option.map_some, Option.some.injEq, renameFDState, map_inv_toFun, FinSet.map_insert, renameMsgRec, renameFDKey]
      | fromMsg mi =>
        dsimp only []
        simp only [renameFDEnv, List.getElem?_map]
        cases hm : env.msgs[mi]? with
        | none => rfl
        | some r =>
          simp only [Option.map_some, Option.some.injEq, renameFDState, FinSet.map_insert, renameMsgRec]

private theorem step_neqs_sound {b : B} {w : W} {st : m.RState} {env0 : FDEnv sizes Meta D V}
    (hpre : (m.ops.stepBranch b).preGuard.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env0 = true)
    (hmid : (m.ops.stepBranch b).midGuard.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st
      (evalExtremums m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
        (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env0 (m.ops.stepBranch b).extremums) = true) :
    let br := m.ops.stepBranch b
    let env1 := evalExtremums m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env0 br.extremums
    let neqs := guardValFreeNeqs br.midGuard ++ (if br.extremums.isEmpty then guardValFreeNeqs br.preGuard else [])
    ∀ item ∈ neqs, item.1.isValFree = true ∧
      evalFDDataRef m.sem.constData m.sem.defaultData (m.sem.stepData b st.core w) st env1 item.1 ≠ m.sem.constData item.2 := by
  intro br env1 neqs item hmem
  rcases List.mem_append.mp hmem with h1 | h2
  · exact guardValFreeNeqs_sound m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env1 br.midGuard hmid item h1
  · cases hemp : br.extremums.isEmpty with
    | false => rw [hemp] at h2; cases h2
    | true =>
      rw [hemp] at h2
      have hnil : br.extremums = [] := List.isEmpty_iff.mp hemp
      have henv : env1 = env0 := by simp only [env1, hnil, evalExtremums]
      rw [henv]
      exact guardValFreeNeqs_sound m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
        (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env0 br.preGuard hpre item h2

theorem next_rename (p : GroupPerm sizes) (st t : m.RState)
    (hv : m.valid st) (hn : m.rawConcrete.next st t) :
    m.rawConcrete.next (renameFDState p st) (renameFDState p t) := by
  rcases hn with ⟨b, w, keys, subs, msList, hks, hbm, hpre, hmid, hpost, hcore, hmaps, hmsgs⟩
  have hch := m.opsValid_parts.2.1 b |>.2.2.2.2
  simp only [checkStepBranchChoices, Bool.and_eq_true, List.all_eq_true] at hch
  let br := m.ops.stepBranch b
  let env0 := m.emptyEnv keys subs msList
  let env1 := evalExtremums m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
    (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env0 br.extremums
  let neqs := guardValFreeNeqs br.midGuard ++ (if br.extremums.isEmpty then guardValFreeNeqs br.preGuard else [])
  have hneqs := m.step_neqs_sound hpre hmid
  have henv0 : m.emptyEnv (renameKeys p keys) (renameSubs p subs) (msList.map (renameMsgRec p)) = renameFDEnv p env0 := rfl
  have henv1 : evalExtremums m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
      (renameFDState p st) (renameFDEnv p env0) (m.ops.stepBranch b).extremums = renameFDEnv p env1 :=
    evalExtremums_rename p m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st (m.ops.stepBranch b).extremums env0
  refine ⟨b, w, renameKeys p keys, renameSubs p subs, msList.map (renameMsgRec p),
    (bindKSubsets_rename p br.kSubsets subs).mpr hks,
    (bindMsgsOk_rename p st br.msgBinders msList).mpr hbm, ?_, ?_, ?_, hcore, ?_, ?_⟩
  · simp only [renameFDState_core, henv0, FDPureTest.equivariant]; exact hpre
  · simp only [renameFDState_core, henv0, henv1, FDPureTest.equivariant]; exact hmid
  · simp only [renameFDState_core, henv0, henv1]
    rw [FDChoiceTest.equivariant p m.sem.constData m.sem.constData_inj m.sem.defaultData m.sem.constVal
      m.sem.dataToInt m.sem.intToData m.sem.intRank m.sem.recRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
      m.ops.inv st hv br.postGuard env1 neqs hneqs hch.1.1]
    exact hpost
  · simp only [renameFDState_core, henv0, henv1, applyFDMapWrites]
    have hmw := m.foldlM_mapWrites_equivariant p st hv env1 neqs hneqs br.mapWrites st.maps (List.all_eq_true.mpr hch.1.2)
    change br.mapWrites.foldlM _ (renameMaps p st.maps) = some (renameMaps p t.maps)
    rw [hmw]
    change (applyFDMapWrites _ _ _ _ _ _ _ _ _ _ _ st env1 br.mapWrites).map (renameMaps p) = some (renameMaps p t.maps)
    rw [hmaps]; rfl
  · intro ms
    simp only [renameFDState_core, henv0, henv1]
    rw [m.FDMsgStep_eval_equivariant p st hv env1 ms neqs hneqs (br.msgSteps ms) (hch.2 ms (m.completeMS ms))]
    rw [hmsgs ms]; rfl

theorem branchHasError_rename_imp (p : GroupPerm sizes) (b : B) (st : m.RState)
    (hv : m.valid st) (herr : m.branchHasError b st) :
    m.branchHasError b (renameFDState p st) := by
  rcases herr with ⟨w, keys, subs, msList, hks, hbm, hpre, hmid, hrest⟩
  have hch := m.opsValid_parts.2.1 b |>.2.2.2.2
  simp only [checkStepBranchChoices, Bool.and_eq_true, List.all_eq_true] at hch
  let br := m.ops.stepBranch b
  let env0 := m.emptyEnv keys subs msList
  let env1 := evalExtremums m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
    (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env0 br.extremums
  let neqs := guardValFreeNeqs br.midGuard ++ (if br.extremums.isEmpty then guardValFreeNeqs br.preGuard else [])
  have hneqs := m.step_neqs_sound hpre hmid
  have henv0 : m.emptyEnv (renameKeys p keys) (renameSubs p subs) (msList.map (renameMsgRec p)) = renameFDEnv p env0 := rfl
  have henv1 : evalExtremums m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
      (renameFDState p st) (renameFDEnv p env0) (m.ops.stepBranch b).extremums = renameFDEnv p env1 :=
    evalExtremums_rename p m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st (m.ops.stepBranch b).extremums env0
  refine ⟨w, renameKeys p keys, renameSubs p subs, msList.map (renameMsgRec p),
    (bindKSubsets_rename p br.kSubsets subs).mpr hks,
    (bindMsgsOk_rename p st br.msgBinders msList).mpr hbm, ?_, ?_, ?_⟩
  · simp only [renameFDState_core, henv0, FDPureTest.equivariant]; exact hpre
  · simp only [renameFDState_core, henv0, henv1, FDPureTest.equivariant]; exact hmid
  · simp only [renameFDState_core, henv0, henv1]
    rw [FDChoiceTest.equivariant p m.sem.constData m.sem.constData_inj m.sem.defaultData m.sem.constVal
      m.sem.dataToInt m.sem.intToData m.sem.intRank m.sem.recRank
      (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w)
      m.ops.inv st hv br.postGuard env1 neqs hneqs hch.1.1]
    cases hp : br.postGuard.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
        m.sem.recRank (m.sem.stepTest b st.core w) (m.sem.stepData b st.core w) (m.sem.stepVal b st.core w) st env1 with
    | none => trivial
    | some bv =>
      rw [hp] at hrest
      cases bv with
      | false => exact hrest
      | true =>
        rcases hrest with hmw_none | ⟨ms, hms_none⟩
        · left
          simp only [applyFDMapWrites] at hmw_none ⊢
          have hmw := m.foldlM_mapWrites_equivariant p st hv env1 neqs hneqs br.mapWrites st.maps (List.all_eq_true.mpr hch.1.2)
          change br.mapWrites.foldlM _ (renameMaps p st.maps) = none
          rw [hmw, hmw_none]; rfl
        · right
          refine ⟨ms, ?_⟩
          rw [m.FDMsgStep_eval_equivariant p st hv env1 ms neqs hneqs (br.msgSteps ms) (hch.2 ms (m.completeMS ms)), hms_none]
          rfl

theorem safe_rename (p : GroupPerm sizes) (st : m.RState) (hv : m.valid st) :
    m.rawConcrete.safe (renameFDState p st) ↔ m.rawConcrete.safe st := by
  have hobs := m.opsValid_parts.2.2.1
  constructor
  · rintro ⟨ho, hne⟩
    refine ⟨fun keys subs => ?_, fun b herr => hne b (m.branchHasError_rename_imp p b st hv herr)⟩
    have hp := ho (renameKeys p keys) (renameSubs p subs)
    have henv : m.emptyEnv (renameKeys p keys) (renameSubs p subs) [] = renameFDEnv p (m.emptyEnv keys subs []) := rfl
    rw [henv] at hp
    simp only [renameFDState_core] at hp
    rwa [FDChoiceTest.equivariant p m.sem.constData m.sem.constData_inj m.sem.defaultData m.sem.constVal
      m.sem.dataToInt m.sem.intToData m.sem.intRank m.sem.recRank
      (m.sem.obsTest st.core) (m.sem.obsData st.core) (m.sem.obsVal st.core)
      m.ops.inv st hv m.ops.observation (m.emptyEnv keys subs []) [] (fun _ h => nomatch h) hobs] at hp
  · rintro ⟨ho, hne⟩
    refine ⟨fun keys subs => ?_, fun b herr => ?_⟩
    · have hk : renameKeys p (renameKeys p.inverse keys) = keys := by funext i; exact p.right (keys i)
      have hs : renameSubs p (renameSubs p.inverse subs) = subs := by
        funext i k; simp only [renameSubs, renameSub, GroupPerm.inverse, GroupPerm.invFun, Permutation.inverse, (p k.1).right]
      have henv : m.emptyEnv keys subs [] = renameFDEnv p (m.emptyEnv (renameKeys p.inverse keys) (renameSubs p.inverse subs) []) := by
        simp only [emptyEnv, renameFDEnv, List.map_nil, hk, hs]
      simp only [renameFDState_core]
      rw [henv, FDChoiceTest.equivariant p m.sem.constData m.sem.constData_inj m.sem.defaultData m.sem.constVal
        m.sem.dataToInt m.sem.intToData m.sem.intRank m.sem.recRank
        (m.sem.obsTest st.core) (m.sem.obsData st.core) (m.sem.obsVal st.core)
        m.ops.inv st hv m.ops.observation _ [] (fun _ h => nomatch h) hobs]
      exact ho _ _
    · have hv' := validState_rename p m.sem.constData m.sem.constVal m.ops.inv st hv
      have herr' := m.branchHasError_rename_imp p.inverse b (renameFDState p st) hv' herr
      rw [renameFDState_inverse] at herr'
      exact hne b herr'

-- Orbit quotient and certificates back to unrestricted `rawConcrete`.
def Orbit (s t : m.ValidState) : Prop :=
  ∃ p : GroupPerm sizes, renameFDState p s.val = t.val

def orbits : Setoid m.ValidState where
  r := m.Orbit
  iseqv := {
    refl := fun s => ⟨GroupPerm.identity, renameFDState_identity s.val⟩
    symm := by rintro s t ⟨p, hp⟩; exact ⟨p.inverse, by rw [← hp, renameFDState_inverse]⟩
    trans := by rintro s t u ⟨p, hp⟩ ⟨q, hq⟩; exact ⟨p.then q, by rw [renameFDState_then, hp, hq]⟩ }

def project (s : m.ValidState) : Quotient m.orbits := Quotient.mk m.orbits s

theorem project_rename (p : GroupPerm sizes) (s : m.ValidState) :
    m.project (m.renameValid p s) = m.project s :=
  (Quotient.sound (show m.orbits.r s (m.renameValid p s) from ⟨p, rfl⟩)).symm

def validConcrete : System m.ValidState := restrictSystem m.rawConcrete m.valid

def reduced : System (Quotient m.orbits) where
  initial a := ∃ s, m.validConcrete.initial s ∧ m.project s = a
  next a b := ∃ s t, m.project s = a ∧ m.validConcrete.next s t ∧ m.project t = b
  safe a := Quotient.liftOn a m.validConcrete.safe (by
    rintro s t ⟨p, hp⟩
    have hts : t = m.renameValid p s := Subtype.ext hp.symm
    subst hts
    exact propext (m.safe_rename p s.val s.property).symm)

theorem certificate : Certificate m.validConcrete m.reduced m.project := by
  constructor
  · intro a; rfl
  · intro s a
    constructor
    · rintro ⟨x, t, hx, hn, ht⟩
      obtain ⟨p, hp⟩ := Quotient.exact hx
      have hsx : s = m.renameValid p x := Subtype.ext hp.symm
      subst hsx
      refine ⟨m.renameValid p t, m.next_rename p x.val t.val x.property hn, (m.project_rename p t).trans ht⟩
    · rintro ⟨t, hn, ht⟩
      exact ⟨s, t, rfl, hn, ht⟩
  · intro s; rfl

theorem inductive_invariant (st : m.RState) (hr : Reachable m.rawConcrete st) : m.valid st :=
  inductive_invariant_of m.rawConcrete m.valid m.initial_valid m.next_valid st hr

theorem reachable_validConcrete_iff (s : m.ValidState) :
    Reachable m.validConcrete s ↔ Reachable m.rawConcrete s.val :=
  reachable_restrictSystem_iff m.rawConcrete m.valid m.initial_valid m.next_valid s

theorem raw_safety_iff :
    (∀ st : m.RState, Reachable m.rawConcrete st → m.rawConcrete.safe st) ↔
    (∀ s : m.ValidState, Reachable m.validConcrete s → m.validConcrete.safe s) :=
  raw_safety_restrictSystem_iff m.rawConcrete m.valid m.initial_valid m.next_valid

theorem optimization_correct :
    (∀ st : m.RState, Reachable m.rawConcrete st → m.rawConcrete.safe st) ↔
    (∀ a, Reachable m.reduced a → m.reduced.safe a) :=
  m.raw_safety_iff.trans (safety_iff m.certificate)

theorem specification_correct :
    (∀ st : m.RState, Reachable (withStuttering m.rawConcrete) st → m.rawConcrete.safe st) ↔
    (∀ a, Reachable (withStuttering m.reduced) a → m.reduced.safe a) := by
  simpa only [stuttering_reachable_iff] using m.optimization_correct

theorem counterexample_lifts {a} (ha : Reachable m.reduced a) (bad : ¬ m.reduced.safe a) :
    ∃ s : m.ValidState, Reachable m.rawConcrete s.val ∧ m.project s = a ∧ ¬ m.rawConcrete.safe s.val := by
  obtain ⟨s, hs, he⟩ := reachable_backward m.certificate ha
  refine ⟨s, (m.reachable_validConcrete_iff s).mp hs, he, ?_⟩
  intro good; apply bad; rw [← he]; exact (m.certificate.observe s).mp good

theorem deadlock_preserved (s : m.ValidState) :
    (¬ ∃ t : m.RState, m.rawConcrete.next s.val t) ↔ (¬ ∃ a, m.reduced.next (m.project s) a) := by
  constructor
  · intro noStep ⟨a, ha⟩
    obtain ⟨t, ht, _⟩ := (m.certificate.next s a).mp ha
    exact noStep ⟨t.val, ht⟩
  · intro noStep ⟨t, ht⟩
    have hvt := m.next_valid s.val t s.property ht
    exact noStep ⟨m.project ⟨t, hvt⟩, (m.certificate.next s (m.project ⟨t, hvt⟩)).mpr ⟨⟨t, hvt⟩, ht, rfl⟩⟩

theorem orbit_key_equivalent (s t : m.ValidState) :
    m.project s = m.project t ↔ m.Orbit s t :=
  ⟨Quotient.exact, fun h => Quotient.sound (show m.orbits.r s t from h)⟩

def rawConstrained : ConstrainedSystem m.RState where
  toSystem := m.rawConcrete
  initSafe st := ∀ keys subs,
    m.ops.initObservation.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      m.sem.recRank (m.sem.obsTest st.core) (m.sem.obsData st.core) (m.sem.obsVal st.core)
      st (m.emptyEnv keys subs []) = some true
  constraint st := ∀ keys subs,
    m.ops.constraintTest.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      m.sem.recRank (m.sem.obsTest st.core) (m.sem.obsData st.core) (m.sem.obsVal st.core)
      st (m.emptyEnv keys subs []) = some true
  actionConstraint st t := ∀ keys subs,
    m.ops.actionConstraintTest.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.actionTest st.core t.core) (m.sem.actionData st.core t.core) (m.sem.actionVal st.core t.core)
      st (m.emptyEnv keys subs []) = true
  actionSafe st t := ∀ keys subs,
    m.ops.actionObservation.eval m.sem.constData m.sem.defaultData m.sem.constVal m.sem.dataToInt m.sem.intToData m.sem.intRank
      (m.sem.actionTest st.core t.core) (m.sem.actionData st.core t.core) (m.sem.actionVal st.core t.core)
      st (m.emptyEnv keys subs []) = true

theorem initSafe_rename (p : GroupPerm sizes) (st : m.RState) (hv : m.valid st) :
    m.rawConstrained.initSafe (renameFDState p st) ↔ m.rawConstrained.initSafe st := by
  have hjust := m.opsValid_parts.2.2.2.1
  constructor
  · intro h keys subs
    have hp := h (renameKeys p keys) (renameSubs p subs)
    have henv : m.emptyEnv (renameKeys p keys) (renameSubs p subs) [] = renameFDEnv p (m.emptyEnv keys subs []) := rfl
    rw [henv] at hp
    simp only [renameFDState_core] at hp
    rwa [FDChoiceTest.equivariant p m.sem.constData m.sem.constData_inj m.sem.defaultData m.sem.constVal
      m.sem.dataToInt m.sem.intToData m.sem.intRank m.sem.recRank
      (m.sem.obsTest st.core) (m.sem.obsData st.core) (m.sem.obsVal st.core)
      m.ops.inv st hv m.ops.initObservation _ [] (fun _ h => nomatch h) hjust] at hp
  · intro h keys subs
    have hk : renameKeys p (renameKeys p.inverse keys) = keys := by funext i; exact p.right (keys i)
    have hs : renameSubs p (renameSubs p.inverse subs) = subs := by
      funext i k; simp only [renameSubs, renameSub, GroupPerm.inverse, GroupPerm.invFun, Permutation.inverse, (p k.1).right]
    have henv : m.emptyEnv keys subs [] = renameFDEnv p (m.emptyEnv (renameKeys p.inverse keys) (renameSubs p.inverse subs) []) := by
      simp only [emptyEnv, renameFDEnv, List.map_nil, hk, hs]
    simp only [renameFDState_core]
    rw [henv, FDChoiceTest.equivariant p m.sem.constData m.sem.constData_inj m.sem.defaultData m.sem.constVal
      m.sem.dataToInt m.sem.intToData m.sem.intRank m.sem.recRank
      (m.sem.obsTest st.core) (m.sem.obsData st.core) (m.sem.obsVal st.core)
      m.ops.inv st hv m.ops.initObservation _ [] (fun _ h => nomatch h) hjust]
    exact h _ _

theorem constraint_rename (p : GroupPerm sizes) (st : m.RState) (hv : m.valid st) :
    m.rawConstrained.constraint (renameFDState p st) ↔ m.rawConstrained.constraint st := by
  have hjust := m.opsValid_parts.2.2.2.2
  constructor
  · intro h keys subs
    have hp := h (renameKeys p keys) (renameSubs p subs)
    have henv : m.emptyEnv (renameKeys p keys) (renameSubs p subs) [] = renameFDEnv p (m.emptyEnv keys subs []) := rfl
    rw [henv] at hp
    simp only [renameFDState_core] at hp
    rwa [FDChoiceTest.equivariant p m.sem.constData m.sem.constData_inj m.sem.defaultData m.sem.constVal
      m.sem.dataToInt m.sem.intToData m.sem.intRank m.sem.recRank
      (m.sem.obsTest st.core) (m.sem.obsData st.core) (m.sem.obsVal st.core)
      m.ops.inv st hv m.ops.constraintTest _ [] (fun _ h => nomatch h) hjust] at hp
  · intro h keys subs
    have hk : renameKeys p (renameKeys p.inverse keys) = keys := by funext i; exact p.right (keys i)
    have hs : renameSubs p (renameSubs p.inverse subs) = subs := by
      funext i k; simp only [renameSubs, renameSub, GroupPerm.inverse, GroupPerm.invFun, Permutation.inverse, (p k.1).right]
    have henv : m.emptyEnv keys subs [] = renameFDEnv p (m.emptyEnv (renameKeys p.inverse keys) (renameSubs p.inverse subs) []) := by
      simp only [emptyEnv, renameFDEnv, List.map_nil, hk, hs]
    simp only [renameFDState_core]
    rw [henv, FDChoiceTest.equivariant p m.sem.constData m.sem.constData_inj m.sem.defaultData m.sem.constVal
      m.sem.dataToInt m.sem.intToData m.sem.intRank m.sem.recRank
      (m.sem.obsTest st.core) (m.sem.obsData st.core) (m.sem.obsVal st.core)
      m.ops.inv st hv m.ops.constraintTest _ [] (fun _ h => nomatch h) hjust]
    exact h _ _

theorem actionConstraint_rename (p : GroupPerm sizes) (st t : m.RState) :
    m.rawConstrained.actionConstraint (renameFDState p st) (renameFDState p t) ↔
      m.rawConstrained.actionConstraint st t := by
  constructor
  · intro h keys subs
    have hp := h (renameKeys p keys) (renameSubs p subs)
    have henv : m.emptyEnv (renameKeys p keys) (renameSubs p subs) [] = renameFDEnv p (m.emptyEnv keys subs []) := rfl
    rw [henv] at hp
    simp only [renameFDState_core] at hp
    rwa [FDPureTest.equivariant] at hp
  · intro h keys subs
    have hk : renameKeys p (renameKeys p.inverse keys) = keys := by funext i; exact p.right (keys i)
    have hs : renameSubs p (renameSubs p.inverse subs) = subs := by
      funext i k; simp only [renameSubs, renameSub, GroupPerm.inverse, GroupPerm.invFun, Permutation.inverse, (p k.1).right]
    have henv : m.emptyEnv keys subs [] = renameFDEnv p (m.emptyEnv (renameKeys p.inverse keys) (renameSubs p.inverse subs) []) := by
      simp only [emptyEnv, renameFDEnv, List.map_nil, hk, hs]
    simp only [renameFDState_core]
    rw [henv, FDPureTest.equivariant]
    exact h _ _

theorem actionSafe_rename (p : GroupPerm sizes) (st t : m.RState) :
    m.rawConstrained.actionSafe (renameFDState p st) (renameFDState p t) ↔
      m.rawConstrained.actionSafe st t := by
  constructor
  · intro h keys subs
    have hp := h (renameKeys p keys) (renameSubs p subs)
    have henv : m.emptyEnv (renameKeys p keys) (renameSubs p subs) [] = renameFDEnv p (m.emptyEnv keys subs []) := rfl
    rw [henv] at hp
    simp only [renameFDState_core] at hp
    rwa [FDPureTest.equivariant] at hp
  · intro h keys subs
    have hk : renameKeys p (renameKeys p.inverse keys) = keys := by funext i; exact p.right (keys i)
    have hs : renameSubs p (renameSubs p.inverse subs) = subs := by
      funext i k; simp only [renameSubs, renameSub, GroupPerm.inverse, GroupPerm.invFun, Permutation.inverse, (p k.1).right]
    have henv : m.emptyEnv keys subs [] = renameFDEnv p (m.emptyEnv (renameKeys p.inverse keys) (renameSubs p.inverse subs) []) := by
      simp only [emptyEnv, renameFDEnv, List.map_nil, hk, hs]
    simp only [renameFDState_core]
    rw [henv, FDPureTest.equivariant]
    exact h _ _

def validConstrained : ConstrainedSystem m.ValidState := restrictConstrained m.rawConstrained m.valid

def constrainedReduced : ConstrainedSystem (Quotient m.orbits) where
  toSystem := m.reduced
  initSafe a := Quotient.liftOn a m.validConstrained.initSafe (by
    rintro s t ⟨p, hp⟩
    have hts : t = m.renameValid p s := Subtype.ext hp.symm
    subst hts
    exact propext (m.initSafe_rename p s.val s.property).symm)
  constraint a := Quotient.liftOn a m.validConstrained.constraint (by
    rintro s t ⟨p, hp⟩
    have hts : t = m.renameValid p s := Subtype.ext hp.symm
    subst hts
    exact propext (m.constraint_rename p s.val s.property).symm)
  actionConstraint a b := ∃ s t, m.project s = a ∧ m.validConcrete.next s t ∧
    m.validConstrained.actionConstraint s t ∧ m.project t = b
  actionSafe a b := ∀ s t, m.project s = a → m.project t = b → m.validConcrete.next s t →
    m.validConstrained.actionSafe s t

theorem constrained_certificate :
    ConstrainedCertificate m.validConstrained m.constrainedReduced m.project := by
  refine ⟨m.certificate.initial, m.certificate.next, m.certificate.observe, fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_⟩
  · intro s a
    constructor
    · rintro ⟨_, hc, x, y, hx, hxy, hac, hy⟩
      obtain ⟨p, hp⟩ := Quotient.exact hx
      have hsx : s = m.renameValid p x := Subtype.ext hp.symm
      subst hsx
      let t := m.renameValid p y
      have hnext : m.validConcrete.next (m.renameValid p x) t := m.next_rename p x.val y.val x.property hxy
      have hact : m.validConstrained.actionConstraint (m.renameValid p x) t :=
        (m.actionConstraint_rename p x.val y.val).mpr hac
      have hpt : m.project t = a := (m.project_rename p y).trans hy
      have hct : m.validConstrained.constraint t := by
        change m.constrainedReduced.constraint (m.project t); rw [hpt]; exact hc
      exact ⟨t, hnext, hct, hact, hpt⟩
    · rintro ⟨t, hn, hc, hac, rfl⟩
      exact ⟨⟨s, t, rfl, hn, rfl⟩, hc, ⟨s, t, rfl, hn, hac, rfl⟩⟩
  · intro s a
    constructor
    · intro h _ x y hx hy hxy
      obtain ⟨p, hp⟩ := Quotient.exact hx
      have hsx : s = m.renameValid p x := Subtype.ext hp.symm
      subst hsx
      let t := m.renameValid p y
      have hnext : m.validConcrete.next (m.renameValid p x) t := m.next_rename p x.val y.val x.property hxy
      have hpt : m.project t = a := (m.project_rename p y).trans hy
      exact (m.actionSafe_rename p x.val y.val).mp (h t hnext hpt)
    · intro h t hst hpt
      exact h ⟨s, t, rfl, hst, hpt⟩ s t rfl hpt hst

theorem admitted_validConstrained_iff (s : m.ValidState) :
    AdmittedReachable m.validConstrained s ↔ AdmittedReachable m.rawConstrained s.val :=
  admitted_restrictConstrained_iff m.rawConstrained m.valid m.initial_valid m.next_valid s

theorem raw_constrained_safety_iff :
    ConstrainedSafe m.rawConstrained ↔ ConstrainedSafe m.validConstrained :=
  raw_constrained_safety_restrict_iff m.rawConstrained m.valid m.initial_valid m.next_valid

theorem constrained_optimization_correct :
    ConstrainedSafe m.rawConstrained ↔ ConstrainedSafe m.constrainedReduced :=
  m.raw_constrained_safety_iff.trans (constrained_safety_iff m.constrained_certificate)

theorem constrained_init_counterexample_lifts {a}
    (ha : m.constrainedReduced.initial a)
    (bad : ¬ (m.constrainedReduced.safe a ∧ m.constrainedReduced.initSafe a)) :
    ∃ s : m.ValidState, m.rawConstrained.initial s.val ∧ m.project s = a ∧
      ¬ (m.rawConstrained.safe s.val ∧ m.rawConstrained.initSafe s.val) :=
  TlxOptimization.constrained_init_counterexample_lifts m.constrained_certificate ha bad

theorem constrained_step_counterexample_lifts {a b}
    (ha : AdmittedReachable m.constrainedReduced a) (hab : m.constrainedReduced.next a b)
    (bad : ¬ (m.constrainedReduced.safe b ∧ m.constrainedReduced.actionSafe a b)) :
    ∃ s t : m.ValidState, AdmittedReachable m.rawConstrained s.val ∧ m.rawConstrained.next s.val t.val ∧
      m.project s = a ∧ m.project t = b ∧
      ¬ (m.rawConstrained.safe t.val ∧ m.rawConstrained.actionSafe s.val t.val) := by
  obtain ⟨s, t, hs, hst, hps, hpt, hbad⟩ :=
    TlxOptimization.constrained_step_counterexample_lifts m.constrained_certificate ha hab bad
  exact ⟨s, t, (m.admitted_validConstrained_iff s).mp hs, hst, hps, hpt, hbad⟩

theorem admitted_deadlock_preserved :
    (∃ s : m.RState, AdmittedReachable m.rawConstrained s ∧ ¬ ∃ t : m.RState, m.rawConstrained.next s t) ↔
    (∃ a, AdmittedReachable m.constrainedReduced a ∧ ¬ ∃ b, m.constrainedReduced.next a b) :=
  (admitted_deadlock_restrict_iff m.rawConstrained m.valid m.initial_valid m.next_valid).trans
    (constrained_deadlock_iff m.constrained_certificate)

end FDModel
end
end TlxOptimization.KeyedFdChooseRule

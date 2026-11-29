/- Constant-stabilizing permutation subgroup rule IR built on top of
`EquivSymCertificate.lean`.

A model with `d` disjoint scalarset sorts `sizes : Fin d → Nat` and a finite
list of read constant structures `consts : List (ConstVal sizes)` (coupled
multi-sort maps such as `ClientPrimary`, directed/undirected ring adjacency
tables, etc.) is lowered into `EquivRule.Form d (V ⊕ Fin consts.length)` where
`.inl v` reads state variable `v` and `.inr i` reads constant `consts[i]`.

Any sort-preserving permutation `p : GroupPerm sizes` satisfying the computable
decidable stabilizer predicate `fixesConsts consts p = true` commutes with
`liftState consts ops` and therefore preserves `Init`, `Next`, invariants,
constraints, action constraints, and action properties via `EquivRule`'s
generic equivariance theorems. Because `fixesConsts consts` is proved closed
under identity, composition, and inverse, subgroup orbits form a verified
`Setoid` over `Rules.lean` with standard axioms only. Finally, concrete runtime
generators `gens : List (FinPerm sizes)` are checked decidably via
`generatorsValid consts gens = true` and proved to generate a subgroup of the
certified stabilizer. -/
set_option autoImplicit false
namespace TlxOptimization.SubgroupSymRule
open TlxOptimization EquivRule

inductive ConstVal {d : Nat} (sizes : Fin d → Nat) where
  | atom (id : Nat)
  | key (k : Key sizes)
  | seq (xs : List (ConstVal sizes))
  | set (xs : List (ConstVal sizes))
  | fn (entries : List (ConstVal sizes × ConstVal sizes))

mutual
def ConstVal.rename {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) :
    ConstVal sizes → ConstVal sizes
  | .atom id => .atom id
  | .key k => .key (p.toFun k)
  | .seq xs => .seq (ConstVal.renameList p xs)
  | .set xs => .set (ConstVal.renameList p xs)
  | .fn ps => .fn (ConstVal.renamePairs p ps)

def ConstVal.renameList {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) :
    List (ConstVal sizes) → List (ConstVal sizes)
  | [] => []
  | x :: xs => x.rename p :: ConstVal.renameList p xs

def ConstVal.renamePairs {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) :
    List (ConstVal sizes × ConstVal sizes) → List (ConstVal sizes × ConstVal sizes)
  | [] => []
  | (k, v) :: ps => (k.rename p, v.rename p) :: ConstVal.renamePairs p ps
end

theorem ConstVal.renameList_eq_map {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes)
    (xs : List (ConstVal sizes)) :
    ConstVal.renameList p xs = xs.map (ConstVal.rename p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [ConstVal.renameList, List.map_cons, ih]

theorem ConstVal.renamePairs_eq_map {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes)
    (ps : List (ConstVal sizes × ConstVal sizes)) :
    ConstVal.renamePairs p ps = ps.map (fun kv => (kv.1.rename p, kv.2.rename p)) := by
  induction ps with
  | nil => rfl
  | cons kv ps ih =>
    cases kv
    simp only [ConstVal.renamePairs, List.map_cons, ih]

mutual
theorem ConstVal.rename_identity {d : Nat} {sizes : Fin d → Nat} :
    ∀ c : ConstVal sizes, c.rename GroupPerm.identity = c
  | .atom _ => rfl
  | .key ⟨_, _⟩ => rfl
  | .seq xs => congrArg ConstVal.seq (ConstVal.renameList_identity xs)
  | .set xs => congrArg ConstVal.set (ConstVal.renameList_identity xs)
  | .fn ps => congrArg ConstVal.fn (ConstVal.renamePairs_identity ps)

theorem ConstVal.renameList_identity {d : Nat} {sizes : Fin d → Nat} :
    ∀ xs : List (ConstVal sizes), ConstVal.renameList GroupPerm.identity xs = xs
  | [] => rfl
  | x :: xs => by simp only [ConstVal.renameList, ConstVal.rename_identity x, ConstVal.renameList_identity xs]

theorem ConstVal.renamePairs_identity {d : Nat} {sizes : Fin d → Nat} :
    ∀ ps : List (ConstVal sizes × ConstVal sizes), ConstVal.renamePairs GroupPerm.identity ps = ps
  | [] => rfl
  | (k, v) :: ps => by
    simp only [ConstVal.renamePairs, ConstVal.rename_identity k, ConstVal.rename_identity v, ConstVal.renamePairs_identity ps]
end

mutual
theorem ConstVal.rename_then {d : Nat} {sizes : Fin d → Nat} (p q : GroupPerm sizes) :
    ∀ c : ConstVal sizes, c.rename (p.then q) = (c.rename p).rename q
  | .atom _ => rfl
  | .key ⟨_, _⟩ => rfl
  | .seq xs => congrArg ConstVal.seq (ConstVal.renameList_then p q xs)
  | .set xs => congrArg ConstVal.set (ConstVal.renameList_then p q xs)
  | .fn ps => congrArg ConstVal.fn (ConstVal.renamePairs_then p q ps)

theorem ConstVal.renameList_then {d : Nat} {sizes : Fin d → Nat} (p q : GroupPerm sizes) :
    ∀ xs : List (ConstVal sizes), ConstVal.renameList (p.then q) xs = ConstVal.renameList q (ConstVal.renameList p xs)
  | [] => rfl
  | x :: xs => by simp only [ConstVal.renameList, ConstVal.rename_then p q x, ConstVal.renameList_then p q xs]

theorem ConstVal.renamePairs_then {d : Nat} {sizes : Fin d → Nat} (p q : GroupPerm sizes) :
    ∀ ps : List (ConstVal sizes × ConstVal sizes),
      ConstVal.renamePairs (p.then q) ps = ConstVal.renamePairs q (ConstVal.renamePairs p ps)
  | [] => rfl
  | (k, v) :: ps => by
    simp only [ConstVal.renamePairs, ConstVal.rename_then p q k, ConstVal.rename_then p q v, ConstVal.renamePairs_then p q ps]
end

theorem ConstVal.rename_inverse {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) (c : ConstVal sizes) :
    (c.rename p).rename p.inverse = c := by
  rw [← ConstVal.rename_then p p.inverse c, GroupPerm.then_inverse]
  exact ConstVal.rename_identity c

mutual
def ConstVal.depth {d : Nat} {sizes : Fin d → Nat} : ConstVal sizes → Nat
  | .atom _ => 0
  | .key _ => 0
  | .seq xs => 1 + ConstVal.depthList xs
  | .set xs => 1 + ConstVal.depthList xs
  | .fn ps => 1 + ConstVal.depthPairs ps

def ConstVal.depthList {d : Nat} {sizes : Fin d → Nat} : List (ConstVal sizes) → Nat
  | [] => 0
  | x :: xs => max x.depth (ConstVal.depthList xs)

def ConstVal.depthPairs {d : Nat} {sizes : Fin d → Nat} : List (ConstVal sizes × ConstVal sizes) → Nat
  | [] => 0
  | (k, v) :: ps => max (max k.depth v.depth) (ConstVal.depthPairs ps)
end

private theorem ConstVal.depth_mem_list {d : Nat} {sizes : Fin d → Nat}
    {xs : List (ConstVal sizes)} {x : ConstVal sizes} (h : x ∈ xs) :
    x.depth ≤ ConstVal.depthList xs := by
  induction xs with
  | nil => cases h
  | cons a t ih =>
    simp only [ConstVal.depthList]
    rcases List.mem_cons.mp h with rfl | ht
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

private theorem ConstVal.depth_mem_pairs {d : Nat} {sizes : Fin d → Nat}
    {ps : List (ConstVal sizes × ConstVal sizes)} {kv : ConstVal sizes × ConstVal sizes} (h : kv ∈ ps) :
    kv.1.depth ≤ ConstVal.depthPairs ps ∧ kv.2.depth ≤ ConstVal.depthPairs ps := by
  induction ps with
  | nil => cases h
  | cons p t ih =>
    rcases p with ⟨k, v⟩
    simp only [ConstVal.depthPairs]
    rcases List.mem_cons.mp h with rfl | ht
    · exact ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _),
             Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)⟩
    · rcases ih ht with ⟨h1, h2⟩
      exact ⟨Nat.le_trans h1 (Nat.le_max_right _ _), Nat.le_trans h2 (Nat.le_max_right _ _)⟩

mutual
theorem ConstVal.depth_rename {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) :
    ∀ c : ConstVal sizes, (c.rename p).depth = c.depth
  | .atom _ => rfl
  | .key _ => rfl
  | .seq xs => congrArg (1 + ·) (ConstVal.depthList_rename p xs)
  | .set xs => congrArg (1 + ·) (ConstVal.depthList_rename p xs)
  | .fn ps => congrArg (1 + ·) (ConstVal.depthPairs_rename p ps)

theorem ConstVal.depthList_rename {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) :
    ∀ xs : List (ConstVal sizes), ConstVal.depthList (ConstVal.renameList p xs) = ConstVal.depthList xs
  | [] => rfl
  | x :: xs => by simp only [ConstVal.renameList, ConstVal.depthList, ConstVal.depth_rename p x, ConstVal.depthList_rename p xs]

theorem ConstVal.depthPairs_rename {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) :
    ∀ ps : List (ConstVal sizes × ConstVal sizes),
      ConstVal.depthPairs (ConstVal.renamePairs p ps) = ConstVal.depthPairs ps
  | [] => rfl
  | (k, v) :: ps => by
    simp only [ConstVal.renamePairs, ConstVal.depthPairs, ConstVal.depth_rename p k, ConstVal.depth_rename p v,
      ConstVal.depthPairs_rename p ps]
end

def constListEqb {d : Nat} {sizes : Fin d → Nat} (eqb : ConstVal sizes → ConstVal sizes → Bool) :
    List (ConstVal sizes) → List (ConstVal sizes) → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqb x y && constListEqb eqb xs ys
  | _, _ => false

def constPairsEqb {d : Nat} {sizes : Fin d → Nat} (eqb : ConstVal sizes → ConstVal sizes → Bool)
    (ps qs : List (ConstVal sizes × ConstVal sizes)) : Bool :=
  ps.all (fun kv => qs.any (fun q => eqb kv.1 q.1 && eqb kv.2 q.2)) &&
  qs.all (fun q => ps.any (fun kv => eqb kv.1 q.1 && eqb kv.2 q.2))

def constEqbAux {d : Nat} {sizes : Fin d → Nat} : Nat → ConstVal sizes → ConstVal sizes → Bool
  | 0, _, _ => false
  | _ + 1, .atom a, .atom b => a == b
  | _ + 1, .key k1, .key k2 => decide (k1 = k2)
  | n + 1, .seq xs, .seq ys => constListEqb (constEqbAux n) xs ys
  | n + 1, .set xs, .set ys =>
      xs.all (fun x => ys.any (fun y => constEqbAux n x y)) &&
      ys.all (fun y => xs.any (fun x => constEqbAux n x y))
  | n + 1, .fn ps, .fn qs => constPairsEqb (constEqbAux n) ps qs
  | _ + 1, _, _ => false

def constEqb {d : Nat} {sizes : Fin d → Nat} (x y : ConstVal sizes) : Bool :=
  constEqbAux (x.depth + 1) x y

private theorem constListEqb_congr {d : Nat} {sizes : Fin d → Nat}
    {f g : ConstVal sizes → ConstVal sizes → Bool} :
    ∀ (xs ys : List (ConstVal sizes)), (∀ x ∈ xs, ∀ y, f x y = g x y) →
      constListEqb f xs ys = constListEqb g xs ys
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [constListEqb, h x (List.mem_cons_self ..) y,
      constListEqb_congr xs ys (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem list_all_congr {α : Type} {f g : α → Bool} :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) → xs.all f = xs.all g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x (List.mem_cons_self ..),
      list_all_congr xs (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem list_any_congr {α : Type} {f g : α → Bool} :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) → xs.any f = xs.any g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.any_cons, h x (List.mem_cons_self ..),
      list_any_congr xs (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem constEqbAux_irrel {d : Nat} {sizes : Fin d → Nat} :
    ∀ (n m : Nat) (x y : ConstVal sizes), x.depth < n → x.depth < m →
      constEqbAux n x y = constEqbAux m x y
  | 0, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | _, 0, _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, m + 1, x, y, hn, hm => by
    cases x with
    | atom _ => cases y <;> rfl
    | key _ => cases y <;> rfl
    | seq xs =>
      cases y with
      | seq ys =>
        simp only [ConstVal.depth] at hn hm
        exact constListEqb_congr xs ys (fun a ha b =>
          constEqbAux_irrel n m a b (by have := ConstVal.depth_mem_list ha; omega) (by have := ConstVal.depth_mem_list ha; omega))
      | _ => rfl
    | set xs =>
      cases y with
      | set ys =>
        simp only [ConstVal.depth] at hn hm
        simp only [constEqbAux]
        congr 1
        · exact list_all_congr xs (fun a ha => list_any_congr ys (fun b _ =>
            constEqbAux_irrel n m a b (by have := ConstVal.depth_mem_list ha; omega) (by have := ConstVal.depth_mem_list ha; omega)))
        · exact list_all_congr ys (fun b _ => list_any_congr xs (fun a ha =>
            constEqbAux_irrel n m a b (by have := ConstVal.depth_mem_list ha; omega) (by have := ConstVal.depth_mem_list ha; omega)))
      | _ => rfl
    | fn ps =>
      cases y with
      | fn qs =>
        simp only [ConstVal.depth] at hn hm
        simp only [constEqbAux, constPairsEqb]
        congr 1
        · exact list_all_congr ps (fun a ha => list_any_congr qs (fun b _ => by
            have hd := ConstVal.depth_mem_pairs ha
            rw [constEqbAux_irrel n m a.1 b.1 (by omega) (by omega),
                constEqbAux_irrel n m a.2 b.2 (by omega) (by omega)]))
        · exact list_all_congr qs (fun b _ => list_any_congr ps (fun a ha => by
            have hd := ConstVal.depth_mem_pairs ha
            rw [constEqbAux_irrel n m a.1 b.1 (by omega) (by omega),
                constEqbAux_irrel n m a.2 b.2 (by omega) (by omega)]))
      | _ => rfl

theorem constEqb_eq_aux {d : Nat} {sizes : Fin d → Nat} {n : Nat} {x y : ConstVal sizes} (h : x.depth < n) :
    constEqb x y = constEqbAux n x y :=
  constEqbAux_irrel (x.depth + 1) n x y (Nat.lt_succ_self _) h

theorem constEqbAux_refl {d : Nat} {sizes : Fin d → Nat} :
    ∀ (n : Nat) (x : ConstVal sizes), x.depth < n → constEqbAux n x x = true
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, .atom _, _ => by simp only [constEqbAux, beq_self_eq_true]
  | _ + 1, .key _, _ => by simp only [constEqbAux, decide_true]
  | n + 1, .seq xs, h => by
    simp only [ConstVal.depth] at h
    have go : ∀ ys : List (ConstVal sizes), (∀ y ∈ ys, y.depth < n) → constListEqb (constEqbAux n) ys ys = true := by
      intro ys hys
      induction ys with
      | nil => rfl
      | cons a t ih =>
        simp only [constListEqb, Bool.and_eq_true]
        exact ⟨constEqbAux_refl n a (hys a (List.mem_cons_self ..)),
               ih (fun b hb => hys b (List.mem_cons_of_mem _ hb))⟩
    exact go xs (fun a ha => by have := ConstVal.depth_mem_list ha; omega)
  | n + 1, .set xs, h => by
    simp only [ConstVal.depth] at h
    simp only [constEqbAux, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    exact ⟨fun a ha => ⟨a, ha, constEqbAux_refl n a (by have := ConstVal.depth_mem_list ha; omega)⟩,
           fun a ha => ⟨a, ha, constEqbAux_refl n a (by have := ConstVal.depth_mem_list ha; omega)⟩⟩
  | n + 1, .fn ps, h => by
    simp only [ConstVal.depth] at h
    simp only [constEqbAux, constPairsEqb, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    exact ⟨fun a ha => ⟨a, ha, constEqbAux_refl n a.1 (by have := (ConstVal.depth_mem_pairs ha).1; omega),
                               constEqbAux_refl n a.2 (by have := (ConstVal.depth_mem_pairs ha).2; omega)⟩,
           fun a ha => ⟨a, ha, constEqbAux_refl n a.1 (by have := (ConstVal.depth_mem_pairs ha).1; omega),
                               constEqbAux_refl n a.2 (by have := (ConstVal.depth_mem_pairs ha).2; omega)⟩⟩

theorem constEqb_refl {d : Nat} {sizes : Fin d → Nat} (x : ConstVal sizes) :
    constEqb x x = true :=
  constEqbAux_refl (x.depth + 1) x (Nat.lt_succ_self _)

private theorem constListEqb_symm {d : Nat} {sizes : Fin d → Nat} {n : Nat}
    (hsym : ∀ a b : ConstVal sizes, constEqbAux n a b = true → constEqbAux n b a = true) :
    ∀ (xs ys : List (ConstVal sizes)), constListEqb (constEqbAux n) xs ys = true → constListEqb (constEqbAux n) ys xs = true
  | [], [], _ => rfl
  | _ :: _, [], h => Bool.noConfusion h
  | [], _ :: _, h => Bool.noConfusion h
  | x :: xs, y :: ys, h => by
    simp only [constListEqb, Bool.and_eq_true] at h ⊢
    exact ⟨hsym x y h.1, constListEqb_symm hsym xs ys h.2⟩

theorem constEqbAux_symm {d : Nat} {sizes : Fin d → Nat} :
    ∀ (n : Nat) (x y : ConstVal sizes), constEqbAux n x y = true → constEqbAux n y x = true
  | 0, _, _, h => Bool.noConfusion h
  | n + 1, x, y, h => by
    cases x with
    | atom a =>
      cases y with
      | atom b =>
        simp only [constEqbAux, beq_iff_eq] at h ⊢
        exact h.symm
      | _ => exact Bool.noConfusion h
    | key k1 =>
      cases y with
      | key k2 =>
        simp only [constEqbAux, decide_eq_true_eq] at h ⊢
        exact h.symm
      | _ => exact Bool.noConfusion h
    | seq xs =>
      cases y with
      | seq ys => exact constListEqb_symm (constEqbAux_symm n) xs ys h
      | _ => exact Bool.noConfusion h
    | set xs =>
      cases y with
      | set ys =>
        simp only [constEqbAux, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h ⊢
        exact ⟨fun b hb => let ⟨a, ha, hab⟩ := h.2 b hb; ⟨a, ha, constEqbAux_symm n a b hab⟩,
               fun a ha => let ⟨b, hb, hab⟩ := h.1 a ha; ⟨b, hb, constEqbAux_symm n a b hab⟩⟩
      | _ => exact Bool.noConfusion h
    | fn ps =>
      cases y with
      | fn qs =>
        simp only [constEqbAux, constPairsEqb, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h ⊢
        exact ⟨fun b hb => let ⟨a, ha, h1, h2⟩ := h.2 b hb; ⟨a, ha, constEqbAux_symm n a.1 b.1 h1, constEqbAux_symm n a.2 b.2 h2⟩,
               fun a ha => let ⟨b, hb, h1, h2⟩ := h.1 a ha; ⟨b, hb, constEqbAux_symm n a.1 b.1 h1, constEqbAux_symm n a.2 b.2 h2⟩⟩
      | _ => exact Bool.noConfusion h

theorem constEqb_symm {d : Nat} {sizes : Fin d → Nat} {x y : ConstVal sizes} (h : constEqb x y = true) :
    constEqb y x = true := by
  let n := max x.depth y.depth + 1
  have h1 : constEqbAux n x y = true := by rwa [← constEqb_eq_aux (by omega)]
  rw [constEqb_eq_aux (n := n) (by omega)]
  exact constEqbAux_symm n x y h1

private theorem constListEqb_trans {d : Nat} {sizes : Fin d → Nat} {n : Nat}
    (htr : ∀ a b c : ConstVal sizes, constEqbAux n a b = true → constEqbAux n b c = true → constEqbAux n a c = true) :
    ∀ (xs ys zs : List (ConstVal sizes)),
      constListEqb (constEqbAux n) xs ys = true → constListEqb (constEqbAux n) ys zs = true →
      constListEqb (constEqbAux n) xs zs = true
  | [], [], [], _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [constListEqb, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨htr x y z h1.1 h2.1, constListEqb_trans htr xs ys zs h1.2 h2.2⟩
  | [], _ :: _, _, h1, _ => Bool.noConfusion h1
  | _ :: _, [], _, h1, _ => Bool.noConfusion h1
  | [], [], _ :: _, _, h2 => Bool.noConfusion h2
  | _ :: _, _ :: _, [], _, h2 => Bool.noConfusion h2

theorem constEqbAux_trans {d : Nat} {sizes : Fin d → Nat} :
    ∀ (n : Nat) (x y z : ConstVal sizes),
      constEqbAux n x y = true → constEqbAux n y z = true → constEqbAux n x z = true
  | 0, _, _, _, h, _ => Bool.noConfusion h
  | n + 1, x, y, z, h1, h2 => by
    cases x with
    | atom _ =>
      cases y with
      | atom _ =>
        cases z with
        | atom _ =>
          simp only [constEqbAux, beq_iff_eq] at h1 h2 ⊢
          exact h1.trans h2
        | _ => exact Bool.noConfusion h2
      | _ => exact Bool.noConfusion h1
    | key _ =>
      cases y with
      | key _ =>
        cases z with
        | key _ =>
          simp only [constEqbAux, decide_eq_true_eq] at h1 h2 ⊢
          exact h1.trans h2
        | _ => exact Bool.noConfusion h2
      | _ => exact Bool.noConfusion h1
    | seq xs =>
      cases y with
      | seq ys =>
        cases z with
        | seq zs => exact constListEqb_trans (constEqbAux_trans n) xs ys zs h1 h2
        | _ => exact Bool.noConfusion h2
      | _ => exact Bool.noConfusion h1
    | set xs =>
      cases y with
      | set ys =>
        cases z with
        | set zs =>
          simp only [constEqbAux, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h1 h2 ⊢
          exact ⟨fun a ha => let ⟨b, hb, hab⟩ := h1.1 a ha; let ⟨c, hc, hbc⟩ := h2.1 b hb; ⟨c, hc, constEqbAux_trans n a b c hab hbc⟩,
                 fun c hc => let ⟨b, hb, hbc⟩ := h2.2 c hc; let ⟨a, ha, hab⟩ := h1.2 b hb; ⟨a, ha, constEqbAux_trans n a b c hab hbc⟩⟩
        | _ => exact Bool.noConfusion h2
      | _ => exact Bool.noConfusion h1
    | fn ps =>
      cases y with
      | fn qs =>
        cases z with
        | fn rs =>
          simp only [constEqbAux, constPairsEqb, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h1 h2 ⊢
          exact ⟨fun a ha => let ⟨b, hb, h1a, h1b⟩ := h1.1 a ha; let ⟨c, hc, h2a, h2b⟩ := h2.1 b hb;
                   ⟨c, hc, constEqbAux_trans n a.1 b.1 c.1 h1a h2a, constEqbAux_trans n a.2 b.2 c.2 h1b h2b⟩,
                 fun c hc => let ⟨b, hb, h2a, h2b⟩ := h2.2 c hc; let ⟨a, ha, h1a, h1b⟩ := h1.2 b hb;
                   ⟨a, ha, constEqbAux_trans n a.1 b.1 c.1 h1a h2a, constEqbAux_trans n a.2 b.2 c.2 h1b h2b⟩⟩
        | _ => exact Bool.noConfusion h2
      | _ => exact Bool.noConfusion h1

theorem constEqb_trans {d : Nat} {sizes : Fin d → Nat} {x y z : ConstVal sizes}
    (h1 : constEqb x y = true) (h2 : constEqb y z = true) : constEqb x z = true := by
  let n := max (max x.depth y.depth) z.depth + 1
  have hxy : constEqbAux n x y = true := by rwa [← constEqb_eq_aux (by omega)]
  have hyz : constEqbAux n y z = true := by rwa [← constEqb_eq_aux (by omega)]
  rw [constEqb_eq_aux (n := n) (by omega)]
  exact constEqbAux_trans n x y z hxy hyz

private theorem constListEqb_rename {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) {n : Nat}
    (hren : ∀ a b : ConstVal sizes, constEqbAux n (a.rename p) (b.rename p) = constEqbAux n a b) :
    ∀ (xs ys : List (ConstVal sizes)),
      constListEqb (constEqbAux n) (xs.map (ConstVal.rename p)) (ys.map (ConstVal.rename p)) =
        constListEqb (constEqbAux n) xs ys
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [List.map_cons, constListEqb, hren x y, constListEqb_rename p hren xs ys]

theorem constEqbAux_rename {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) :
    ∀ (n : Nat) (x y : ConstVal sizes),
      constEqbAux n (x.rename p) (y.rename p) = constEqbAux n x y
  | 0, _, _ => rfl
  | n + 1, x, y => by
    cases x with
    | atom _ => cases y <;> rfl
    | key k1 =>
      cases y with
      | key k2 =>
        simp only [ConstVal.rename, constEqbAux]
        exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, p.injective])
      | _ => rfl
    | seq xs =>
      cases y with
      | seq ys =>
        change constListEqb (constEqbAux n) (ConstVal.renameList p xs) (ConstVal.renameList p ys) = _
        rw [ConstVal.renameList_eq_map, ConstVal.renameList_eq_map]
        exact constListEqb_rename p (constEqbAux_rename p n) xs ys
      | _ => rfl
    | set xs =>
      cases y with
      | set ys =>
        change ((ConstVal.renameList p xs).all (fun x' => (ConstVal.renameList p ys).any (fun y' => constEqbAux n x' y')) &&
                (ConstVal.renameList p ys).all (fun y' => (ConstVal.renameList p xs).any (fun x' => constEqbAux n x' y'))) = _
        rw [ConstVal.renameList_eq_map, ConstVal.renameList_eq_map]
        simp only [List.all_map, List.any_map, Function.comp_def, constEqbAux_rename p n]
        rfl
      | _ => rfl
    | fn ps =>
      cases y with
      | fn qs =>
        change constPairsEqb (constEqbAux n) (ConstVal.renamePairs p ps) (ConstVal.renamePairs p qs) = _
        rw [ConstVal.renamePairs_eq_map, ConstVal.renamePairs_eq_map]
        simp only [constPairsEqb, List.all_map, List.any_map, Function.comp_def, constEqbAux_rename p n]
        rfl
      | _ => rfl

theorem constEqb_rename {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) (x y : ConstVal sizes) :
    constEqb (x.rename p) (y.rename p) = constEqb x y := by
  unfold constEqb
  rw [ConstVal.depth_rename]
  exact constEqbAux_rename p (x.depth + 1) x y

def fixesConsts {d : Nat} {sizes : Fin d → Nat} (consts : List (ConstVal sizes)) (p : GroupPerm sizes) : Bool :=
  consts.all (fun c => constEqb (c.rename p) c)

theorem fixesConsts_identity {d : Nat} {sizes : Fin d → Nat} (consts : List (ConstVal sizes)) :
    fixesConsts consts GroupPerm.identity = true := by
  simp only [fixesConsts, List.all_eq_true]
  intro c _
  rw [ConstVal.rename_identity]
  exact constEqb_refl c

theorem fixesConsts_then {d : Nat} {sizes : Fin d → Nat} (consts : List (ConstVal sizes))
    (p q : GroupPerm sizes) (hp : fixesConsts consts p = true) (hq : fixesConsts consts q = true) :
    fixesConsts consts (p.then q) = true := by
  simp only [fixesConsts, List.all_eq_true] at hp hq ⊢
  intro c hc
  rw [ConstVal.rename_then]
  have h1 : constEqb ((c.rename p).rename q) (c.rename q) = true := by
    rw [constEqb_rename]
    exact hp c hc
  exact constEqb_trans h1 (hq c hc)

theorem fixesConsts_inverse {d : Nat} {sizes : Fin d → Nat} (consts : List (ConstVal sizes))
    (p : GroupPerm sizes) (hp : fixesConsts consts p = true) :
    fixesConsts consts p.inverse = true := by
  simp only [fixesConsts, List.all_eq_true] at hp ⊢
  intro c hc
  have h1 : constEqb ((c.rename p).rename p.inverse) (c.rename p.inverse) = true := by
    rw [constEqb_rename]
    exact hp c hc
  rw [ConstVal.rename_inverse] at h1
  exact constEqb_symm h1

/-- Concrete finite sort-preserving permutation table, decidably validated via
`isValid` and `fixesConsts`. -/
structure FinPerm {d : Nat} (sizes : Fin d → Nat) where
  toFun : ∀ g : Fin d, Fin (sizes g) → Fin (sizes g)
  invFun : ∀ g : Fin d, Fin (sizes g) → Fin (sizes g)

def FinPerm.apply {d : Nat} {sizes : Fin d → Nat} (fp : FinPerm sizes) (k : Key sizes) : Key sizes :=
  ⟨k.1, fp.toFun k.1 k.2⟩

def FinPerm.ofTables {d : Nat} {sizes : Fin d → Nat}
    (toTab invTab : List (List Nat)) : FinPerm sizes where
  toFun g i :=
    let v := (toTab[g.val]?.bind (fun row => row[i.val]?)).getD i.val
    if h : v < sizes g then ⟨v, h⟩ else i
  invFun g i :=
    let v := (invTab[g.val]?.bind (fun row => row[i.val]?)).getD i.val
    if h : v < sizes g then ⟨v, h⟩ else i

def FinPerm.isValid {d : Nat} {sizes : Fin d → Nat} (fp : FinPerm sizes) : Bool :=
  (List.finRange d).all fun g =>
    (List.finRange (sizes g)).all fun i =>
      decide (fp.invFun g (fp.toFun g i) = i) && decide (fp.toFun g (fp.invFun g i) = i)

def FinPerm.toGroupPerm {d : Nat} {sizes : Fin d → Nat} (fp : FinPerm sizes) (h : fp.isValid = true) :
    GroupPerm sizes :=
  fun g => {
    toFun := fp.toFun g
    invFun := fp.invFun g
    left := fun i => by
      have hg := (List.all_eq_true.mp h) g (List.mem_finRange g)
      have hi := (List.all_eq_true.mp hg) i (List.mem_finRange i)
      exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hi).1
    right := fun i => by
      have hg := (List.all_eq_true.mp h) g (List.mem_finRange g)
      have hi := (List.all_eq_true.mp hg) i (List.mem_finRange i)
      exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hi).2
  }

mutual
def ConstVal.renameFin {d : Nat} {sizes : Fin d → Nat} (fp : FinPerm sizes) :
    ConstVal sizes → ConstVal sizes
  | .atom id => .atom id
  | .key k => .key (fp.apply k)
  | .seq xs => .seq (ConstVal.renameFinList fp xs)
  | .set xs => .set (ConstVal.renameFinList fp xs)
  | .fn ps => .fn (ConstVal.renameFinPairs fp ps)

def ConstVal.renameFinList {d : Nat} {sizes : Fin d → Nat} (fp : FinPerm sizes) :
    List (ConstVal sizes) → List (ConstVal sizes)
  | [] => []
  | x :: xs => x.renameFin fp :: ConstVal.renameFinList fp xs

def ConstVal.renameFinPairs {d : Nat} {sizes : Fin d → Nat} (fp : FinPerm sizes) :
    List (ConstVal sizes × ConstVal sizes) → List (ConstVal sizes × ConstVal sizes)
  | [] => []
  | (k, v) :: ps => (k.renameFin fp, v.renameFin fp) :: ConstVal.renameFinPairs fp ps
end

mutual
theorem ConstVal.renameFin_eq_rename {d : Nat} {sizes : Fin d → Nat} (fp : FinPerm sizes) (h : fp.isValid = true) :
    ∀ c : ConstVal sizes, c.renameFin fp = c.rename (fp.toGroupPerm h)
  | .atom _ => rfl
  | .key ⟨_, _⟩ => rfl
  | .seq xs => congrArg ConstVal.seq (ConstVal.renameFinList_eq_rename fp h xs)
  | .set xs => congrArg ConstVal.set (ConstVal.renameFinList_eq_rename fp h xs)
  | .fn ps => congrArg ConstVal.fn (ConstVal.renameFinPairs_eq_rename fp h ps)

theorem ConstVal.renameFinList_eq_rename {d : Nat} {sizes : Fin d → Nat} (fp : FinPerm sizes) (h : fp.isValid = true) :
    ∀ xs : List (ConstVal sizes), ConstVal.renameFinList fp xs = ConstVal.renameList (fp.toGroupPerm h) xs
  | [] => rfl
  | x :: xs => by
    simp only [ConstVal.renameFinList, ConstVal.renameList, ConstVal.renameFin_eq_rename fp h x,
      ConstVal.renameFinList_eq_rename fp h xs]

theorem ConstVal.renameFinPairs_eq_rename {d : Nat} {sizes : Fin d → Nat} (fp : FinPerm sizes) (h : fp.isValid = true) :
    ∀ ps : List (ConstVal sizes × ConstVal sizes), ConstVal.renameFinPairs fp ps = ConstVal.renamePairs (fp.toGroupPerm h) ps
  | [] => rfl
  | (k, v) :: ps => by
    simp only [ConstVal.renameFinPairs, ConstVal.renamePairs, ConstVal.renameFin_eq_rename fp h k,
      ConstVal.renameFin_eq_rename fp h v, ConstVal.renameFinPairs_eq_rename fp h ps]
end

def FinPerm.fixesConsts {d : Nat} {sizes : Fin d → Nat} (consts : List (ConstVal sizes)) (fp : FinPerm sizes) : Bool :=
  consts.all (fun c => constEqb (c.renameFin fp) c)

def generatorsValid {d : Nat} {sizes : Fin d → Nat} (consts : List (ConstVal sizes)) (gens : List (FinPerm sizes)) : Bool :=
  gens.all (fun fp => fp.isValid && fp.fixesConsts consts)

theorem FinPerm.fixesConsts_eq {d : Nat} {sizes : Fin d → Nat} (consts : List (ConstVal sizes))
    (fp : FinPerm sizes) (h : fp.isValid = true) :
    fp.fixesConsts consts = SubgroupSymRule.fixesConsts consts (fp.toGroupPerm h) := by
  unfold FinPerm.fixesConsts SubgroupSymRule.fixesConsts
  exact list_all_congr consts (fun c _ => by rw [ConstVal.renameFin_eq_rename fp h c])

theorem generated_word_in_subgroup {d : Nat} {sizes : Fin d → Nat}
    {consts : List (ConstVal sizes)} {gens : List (FinPerm sizes)}
    (hgens : generatorsValid consts gens = true) :
    ∀ (word : List (FinPerm sizes)), (∀ fp ∈ word, fp ∈ gens) →
      ∃ p : GroupPerm sizes, fixesConsts consts p = true ∧
        (∀ k, p.toFun k = word.foldl (fun acc fp => fp.apply acc) k)
  | [], _ => ⟨GroupPerm.identity, fixesConsts_identity consts, fun ⟨_, _⟩ => rfl⟩
  | fp :: rest, hmem => by
    have hfp_mem : fp ∈ gens := hmem fp (List.mem_cons_self ..)
    have hfp_all := (List.all_eq_true.mp hgens) fp hfp_mem
    have hvalid : fp.isValid = true := (Bool.and_eq_true _ _ |>.mp hfp_all).1
    have hfix_fp : fixesConsts consts (fp.toGroupPerm hvalid) = true := by
      rw [← FinPerm.fixesConsts_eq consts fp hvalid]
      exact (Bool.and_eq_true _ _ |>.mp hfp_all).2
    obtain ⟨q, hfix_q, hq_fun⟩ := generated_word_in_subgroup hgens rest (fun g hg => hmem g (List.mem_cons_of_mem _ hg))
    refine ⟨(fp.toGroupPerm hvalid).then q, fixesConsts_then consts _ q hfix_fp hfix_q, fun k => ?_⟩
    cases k with
    | mk g i =>
      simp only [List.foldl_cons]
      exact hq_fun (fp.apply ⟨g, i⟩)

noncomputable section

mutual
def ConstVal.toRaw {d : Nat} {sizes : Fin d → Nat} {A : Type} (ops : AtomOps A) :
    ConstVal sizes → RawVal (Key sizes) A
  | .atom id => .atom (ops.atomVal id)
  | .key k => .key k
  | .seq xs => .seq (ConstVal.toRawList ops xs)
  | .set xs => .set (ConstVal.toRawList ops xs)
  | .fn ps => .fn (ConstVal.toRawPairs ops ps)

def ConstVal.toRawList {d : Nat} {sizes : Fin d → Nat} {A : Type} (ops : AtomOps A) :
    List (ConstVal sizes) → List (RawVal (Key sizes) A)
  | [] => []
  | x :: xs => x.toRaw ops :: ConstVal.toRawList ops xs

def ConstVal.toRawPairs {d : Nat} {sizes : Fin d → Nat} {A : Type} (ops : AtomOps A) :
    List (ConstVal sizes × ConstVal sizes) → List (RawVal (Key sizes) A × RawVal (Key sizes) A)
  | [] => []
  | (k, v) :: ps => (k.toRaw ops, v.toRaw ops) :: ConstVal.toRawPairs ops ps
end

theorem ConstVal.toRawList_eq_map {d : Nat} {sizes : Fin d → Nat} {A : Type} (ops : AtomOps A)
    (xs : List (ConstVal sizes)) :
    ConstVal.toRawList ops xs = xs.map (ConstVal.toRaw ops) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [ConstVal.toRawList, List.map_cons, ih]

theorem ConstVal.toRawPairs_eq_map {d : Nat} {sizes : Fin d → Nat} {A : Type} (ops : AtomOps A)
    (ps : List (ConstVal sizes × ConstVal sizes)) :
    ConstVal.toRawPairs ops ps = ps.map (fun kv => (kv.1.toRaw ops, kv.2.toRaw ops)) := by
  induction ps with
  | nil => rfl
  | cons kv ps ih =>
    cases kv
    simp only [ConstVal.toRawPairs, List.map_cons, ih]

mutual
theorem ConstVal.toRaw_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} (p : GroupPerm sizes) (ops : AtomOps A) :
    ∀ c : ConstVal sizes, (c.rename p).toRaw ops = renameRaw p (c.toRaw ops)
  | .atom _ => rfl
  | .key _ => rfl
  | .seq xs => congrArg RawVal.seq (ConstVal.toRawList_rename p ops xs)
  | .set xs => congrArg RawVal.set (ConstVal.toRawList_rename p ops xs)
  | .fn ps => congrArg RawVal.fn (ConstVal.toRawPairs_rename p ops ps)

theorem ConstVal.toRawList_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} (p : GroupPerm sizes) (ops : AtomOps A) :
    ∀ xs : List (ConstVal sizes), ConstVal.toRawList ops (ConstVal.renameList p xs) = renameRawList p (ConstVal.toRawList ops xs)
  | [] => rfl
  | x :: xs => by
    simp only [ConstVal.renameList, ConstVal.toRawList, renameRawList, ConstVal.toRaw_rename p ops x,
      ConstVal.toRawList_rename p ops xs]

theorem ConstVal.toRawPairs_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} (p : GroupPerm sizes) (ops : AtomOps A) :
    ∀ ps : List (ConstVal sizes × ConstVal sizes),
      ConstVal.toRawPairs ops (ConstVal.renamePairs p ps) = renameRawPairs p (ConstVal.toRawPairs ops ps)
  | [] => rfl
  | (k, v) :: ps => by
    simp only [ConstVal.renamePairs, ConstVal.toRawPairs, renameRawPairs, ConstVal.toRaw_rename p ops k,
      ConstVal.toRaw_rename p ops v, ConstVal.toRawPairs_rename p ops ps]
end

mutual
theorem ConstVal.rawDepth_toRaw {d : Nat} {sizes : Fin d → Nat} {A : Type} (ops : AtomOps A) :
    ∀ c : ConstVal sizes, rawDepth (c.toRaw ops) = c.depth
  | .atom _ => rfl
  | .key _ => rfl
  | .seq xs => congrArg (1 + ·) (ConstVal.rawDepthList_toRaw ops xs)
  | .set xs => congrArg (1 + ·) (ConstVal.rawDepthList_toRaw ops xs)
  | .fn ps => congrArg (1 + ·) (ConstVal.rawDepthPairs_toRaw ops ps)

theorem ConstVal.rawDepthList_toRaw {d : Nat} {sizes : Fin d → Nat} {A : Type} (ops : AtomOps A) :
    ∀ xs : List (ConstVal sizes), rawDepthList (ConstVal.toRawList ops xs) = ConstVal.depthList xs
  | [] => rfl
  | x :: xs => by simp only [ConstVal.toRawList, rawDepthList, ConstVal.depthList, ConstVal.rawDepth_toRaw ops x, ConstVal.rawDepthList_toRaw ops xs]

theorem ConstVal.rawDepthPairs_toRaw {d : Nat} {sizes : Fin d → Nat} {A : Type} (ops : AtomOps A) :
    ∀ ps : List (ConstVal sizes × ConstVal sizes), rawDepthPairs (ConstVal.toRawPairs ops ps) = ConstVal.depthPairs ps
  | [] => rfl
  | (k, v) :: ps => by
    simp only [ConstVal.toRawPairs, rawDepthPairs, ConstVal.depthPairs, ConstVal.rawDepth_toRaw ops k, ConstVal.rawDepth_toRaw ops v,
      ConstVal.rawDepthPairs_toRaw ops ps]
end

private theorem constListEqb_sound {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) {n : Nat}
    (hsound : ∀ a b : ConstVal sizes, constEqbAux n a b = true → ValEqAux n (a.toRaw ops) (b.toRaw ops)) :
    ∀ (base : Nat) (xs ys : List (ConstVal sizes)),
      constListEqb (constEqbAux n) xs ys = true →
      fnPairsEq (ValEqAux n)
        (seqPairsAux HasNatAtom.natAtom base (xs.map (ConstVal.toRaw ops)))
        (seqPairsAux HasNatAtom.natAtom base (ys.map (ConstVal.toRaw ops)))
  | _, [], [], _ => by
    simp only [List.map_nil, seqPairsAux]
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | _, [], _ :: _, h => Bool.noConfusion h
  | _, _ :: _, [], h => Bool.noConfusion h
  | base, x :: xs, y :: ys, h => by
    simp only [constListEqb, Bool.and_eq_true] at h
    rcases constListEqb_sound ops hsound (base + 1) xs ys h.2 with ⟨h1, h2⟩
    have hxy := hsound x y h.1
    have hbase : ValEqAux n (RawVal.atom (K := Key sizes) (HasNatAtom.natAtom (A := A) base))
        (RawVal.atom (K := Key sizes) (HasNatAtom.natAtom (A := A) base)) := by
      cases n with
      | zero => exact False.elim hxy
      | succ _ => rfl
    simp only [List.map_cons, seqPairsAux]
    constructor
    · intro kv hkv
      rcases List.mem_cons.mp hkv with rfl | htail
      · exact ⟨(.atom (HasNatAtom.natAtom base), y.toRaw ops), List.Mem.head _, ⟨hbase, hxy⟩⟩
      · rcases h1 kv htail with ⟨q, hq, hq1, hq2⟩
        exact ⟨q, List.Mem.tail _ hq, ⟨hq1, hq2⟩⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | htail
      · exact ⟨(.atom (HasNatAtom.natAtom base), x.toRaw ops), List.Mem.head _, ⟨hbase, hxy⟩⟩
      · rcases h2 q htail with ⟨kv, hkv, hkv1, hkv2⟩
        exact ⟨kv, List.Mem.tail _ hkv, ⟨hkv1, hkv2⟩⟩

theorem constEqbAux_sound {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] (ops : AtomOps A) :
    ∀ (n : Nat) (x y : ConstVal sizes),
      constEqbAux n x y = true → ValEqAux n (x.toRaw ops) (y.toRaw ops)
  | 0, _, _, h => Bool.noConfusion h
  | n + 1, x, y, h => by
    cases x with
    | atom a =>
      cases y with
      | atom b =>
        simp only [constEqbAux, beq_iff_eq] at h
        subst h; rfl
      | _ => exact Bool.noConfusion h
    | key k1 =>
      cases y with
      | key k2 =>
        simp only [constEqbAux, decide_eq_true_eq] at h
        subst h; rfl
      | _ => exact Bool.noConfusion h
    | seq xs =>
      cases y with
      | seq ys =>
        change fnPairsEq (ValEqAux n) (seqPairs (ConstVal.toRawList ops xs)) (seqPairs (ConstVal.toRawList ops ys))
        rw [ConstVal.toRawList_eq_map, ConstVal.toRawList_eq_map]
        exact constListEqb_sound ops (constEqbAux_sound ops n) 1 xs ys h
      | _ => exact Bool.noConfusion h
    | set xs =>
      cases y with
      | set ys =>
        simp only [constEqbAux, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
        change (∀ a ∈ ConstVal.toRawList ops xs, ∃ b ∈ ConstVal.toRawList ops ys, ValEqAux n a b) ∧
               (∀ b ∈ ConstVal.toRawList ops ys, ∃ a ∈ ConstVal.toRawList ops xs, ValEqAux n a b)
        rw [ConstVal.toRawList_eq_map, ConstVal.toRawList_eq_map]
        constructor
        · intro a' ha'
          rcases List.mem_map.mp ha' with ⟨a, ha, rfl⟩
          rcases h.1 a ha with ⟨b, hb, hab⟩
          exact ⟨b.toRaw ops, List.mem_map_of_mem hb, constEqbAux_sound ops n a b hab⟩
        · intro b' hb'
          rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩
          rcases h.2 b hb with ⟨a, ha, hab⟩
          exact ⟨a.toRaw ops, List.mem_map_of_mem ha, constEqbAux_sound ops n a b hab⟩
      | _ => exact Bool.noConfusion h
    | fn ps =>
      cases y with
      | fn qs =>
        simp only [constEqbAux, constPairsEqb, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
        change fnPairsEq (ValEqAux n) (ConstVal.toRawPairs ops ps) (ConstVal.toRawPairs ops qs)
        rw [ConstVal.toRawPairs_eq_map, ConstVal.toRawPairs_eq_map]
        constructor
        · intro a' ha'
          rcases List.mem_map.mp ha' with ⟨a, ha, rfl⟩
          rcases h.1 a ha with ⟨b, hb, h1, h2⟩
          exact ⟨(b.1.toRaw ops, b.2.toRaw ops), List.mem_map_of_mem hb,
            constEqbAux_sound ops n a.1 b.1 h1, constEqbAux_sound ops n a.2 b.2 h2⟩
        · intro b' hb'
          rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩
          rcases h.2 b hb with ⟨a, ha, h1, h2⟩
          exact ⟨(a.1.toRaw ops, a.2.toRaw ops), List.mem_map_of_mem ha,
            constEqbAux_sound ops n a.1 b.1 h1, constEqbAux_sound ops n a.2 b.2 h2⟩
      | _ => exact Bool.noConfusion h

def ConstVal.toVal {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] (ops : AtomOps A)
    (c : ConstVal sizes) : Val sizes A :=
  mkVal (c.toRaw ops)

theorem ConstVal.toVal_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (ops : AtomOps A) (c : ConstVal sizes) :
    (c.rename p).toVal ops = renameVal p (c.toVal ops) := by
  unfold ConstVal.toVal
  rw [renameVal_mk, ConstVal.toRaw_rename]

theorem constEqb_sound {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] (ops : AtomOps A)
    {x y : ConstVal sizes} (h : constEqb x y = true) :
    x.toVal ops = y.toVal ops := by
  apply Quotient.sound
  show ValEq (x.toRaw ops) (y.toRaw ops)
  unfold ValEq
  rw [ConstVal.rawDepth_toRaw]
  exact constEqbAux_sound ops (x.depth + 1) x y h

theorem fixesConsts_toVal {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) {consts : List (ConstVal sizes)} {p : GroupPerm sizes}
    (hfix : fixesConsts consts p = true) {c : ConstVal sizes} (hc : c ∈ consts) :
    renameVal p (c.toVal ops) = c.toVal ops := by
  rw [← ConstVal.toVal_rename]
  exact constEqb_sound ops ((List.all_eq_true.mp hfix) c hc)

def liftState {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (consts : List (ConstVal sizes)) (ops : AtomOps A) (s : State V sizes A) :
    State (V ⊕ Fin consts.length) sizes A
  | .inl v => s v
  | .inr i => (consts[i]).toVal ops

theorem liftState_rename {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    {consts : List (ConstVal sizes)} (ops : AtomOps A) {p : GroupPerm sizes}
    (hfix : fixesConsts consts p = true) (s : State V sizes A) :
    liftState consts ops (renameState p s) = renameState p (liftState consts ops s) := by
  funext x
  cases x with
  | inl v => rfl
  | inr i =>
    simp only [liftState, renameState]
    exact (fixesConsts_toVal ops hfix (List.getElem_mem i.isLt)).symm

def SubgroupOrbit {V : Type} {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (consts : List (ConstVal sizes)) (s t : State V sizes A) : Prop :=
  ∃ p : GroupPerm sizes, fixesConsts consts p = true ∧ renameState p s = t

def subgroupOrbits (V : Type) {d : Nat} (sizes : Fin d → Nat) (A : Type) [HasNatAtom A]
    (consts : List (ConstVal sizes)) : Setoid (State V sizes A) where
  r := SubgroupOrbit consts
  iseqv := {
    refl := fun s => ⟨GroupPerm.identity, fixesConsts_identity consts, renameState_identity s⟩
    symm := by
      rintro s t ⟨p, hp, rfl⟩
      exact ⟨p.inverse, fixesConsts_inverse consts p hp, renameState_inverse p s⟩
    trans := by
      rintro s t u ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
      exact ⟨p.then q, fixesConsts_then consts p q hp hq, renameState_then p q s⟩ }

def project {V : Type} {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (consts : List (ConstVal sizes)) (s : State V sizes A) : Quotient (subgroupOrbits V sizes A consts) :=
  Quotient.mk _ s

theorem project_rename {V : Type} {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {consts : List (ConstVal sizes)} {p : GroupPerm sizes}
    (hp : fixesConsts consts p = true) (s : State V sizes A) :
    project consts (renameState p s) = project consts s := by
  have h : project consts s = project consts (renameState p s) :=
    Quotient.sound (show SubgroupOrbit consts s (renameState p s) from ⟨p, hp, rfl⟩)
  exact h.symm

structure Model (d : Nat) (sizes : Fin d → Nat) (V A : Type) (consts : List (ConstVal sizes)) where
  ops : AtomOps A
  initForm : Form d (V ⊕ Fin consts.length)
  nextForm : Form d (V ⊕ Fin consts.length)
  obsForm : Form d (V ⊕ Fin consts.length)
  initObsForm : Form d (V ⊕ Fin consts.length) := .truth true
  constraintForm : Form d (V ⊕ Fin consts.length) := .truth true
  actionConstraintForm : Form d (V ⊕ Fin consts.length) := .truth true
  actionObsForm : Form d (V ⊕ Fin consts.length) := .truth true

namespace Model
variable {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
  {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)

def concrete : System (State V sizes A) where
  initial s := evalForm m.ops (liftState consts m.ops s) (liftState consts m.ops s) emptyEnv m.initForm
  next s t := evalForm m.ops (liftState consts m.ops s) (liftState consts m.ops t) emptyEnv m.nextForm
  safe s := evalForm m.ops (liftState consts m.ops s) (liftState consts m.ops s) emptyEnv m.obsForm

private theorem evalForm_subgroup_rename {p : GroupPerm sizes} (hp : fixesConsts consts p = true)
    (s t : State V sizes A) (f : Form d (V ⊕ Fin consts.length)) :
    evalForm m.ops (liftState consts m.ops (renameState p s)) (liftState consts m.ops (renameState p t)) emptyEnv f ↔
      evalForm m.ops (liftState consts m.ops s) (liftState consts m.ops t) emptyEnv f := by
  rw [liftState_rename m.ops hp s, liftState_rename m.ops hp t]
  have h := evalForm_equivariant p m.ops (liftState consts m.ops s) (liftState consts m.ops t) emptyEnv f
  rwa [renameEnv_empty] at h

theorem init_rename {p : GroupPerm sizes} (hp : fixesConsts consts p = true) (s : State V sizes A) :
    m.concrete.initial (renameState p s) ↔ m.concrete.initial s :=
  m.evalForm_subgroup_rename hp s s m.initForm

theorem next_rename {p : GroupPerm sizes} (hp : fixesConsts consts p = true) (s t : State V sizes A) :
    m.concrete.next (renameState p s) (renameState p t) ↔ m.concrete.next s t :=
  m.evalForm_subgroup_rename hp s t m.nextForm

theorem safe_rename {p : GroupPerm sizes} (hp : fixesConsts consts p = true) (s : State V sizes A) :
    m.concrete.safe (renameState p s) ↔ m.concrete.safe s :=
  m.evalForm_subgroup_rename hp s s m.obsForm

def reduced : System (Quotient (subgroupOrbits V sizes A consts)) where
  initial a := ∃ s, m.concrete.initial s ∧ project consts s = a
  next a b := ∃ s t, project consts s = a ∧ m.concrete.next s t ∧ project consts t = b
  safe a := Quotient.liftOn a m.concrete.safe (by
    rintro s t ⟨p, hp, rfl⟩
    exact propext (m.safe_rename hp s).symm)

theorem certificate : Certificate m.concrete m.reduced (project consts) := by
  constructor
  · intro a
    rfl
  · intro s a
    constructor
    · rintro ⟨x, t, hx, hn, ht⟩
      obtain ⟨p, hp, hpx⟩ := Quotient.exact hx
      refine ⟨renameState p t, ?_, (project_rename hp t).trans ht⟩
      have h := (m.next_rename hp x t).mpr hn
      rw [hpx] at h
      exact h
    · rintro ⟨t, hn, ht⟩
      exact ⟨s, t, rfl, hn, ht⟩
  · intro s
    rfl

theorem optimization_correct :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ a, Reachable m.reduced a → m.reduced.safe a) := safety_iff m.certificate

theorem specification_correct :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ a, Reachable (withStuttering m.reduced) a → m.reduced.safe a) := by
  simpa only [stuttering_reachable_iff] using m.optimization_correct

theorem counterexample_lifts {a} (ha : Reachable m.reduced a) (bad : ¬ m.reduced.safe a) :
    ∃ s, Reachable m.concrete s ∧ project consts s = a ∧ ¬ m.concrete.safe s := by
  obtain ⟨s, hs, he⟩ := reachable_backward m.certificate ha
  refine ⟨s, hs, he, ?_⟩
  intro good
  apply bad
  rw [← he]
  exact (m.certificate.observe s).mp good

theorem deadlock_preserved (s : State V sizes A) :
    (¬ ∃ t, m.concrete.next s t) ↔ (¬ ∃ a, m.reduced.next (project consts s) a) := by
  constructor
  · intro noStep ⟨a, ha⟩
    obtain ⟨t, ht, _⟩ := (m.certificate.next s a).mp ha
    exact noStep ⟨t, ht⟩
  · intro noStep ⟨t, ht⟩
    exact noStep ⟨project consts t, (m.certificate.next s (project consts t)).mpr ⟨t, ht, rfl⟩⟩

theorem orbit_key_equivalent (s t : State V sizes A) :
    project consts s = project consts t ↔ SubgroupOrbit consts s t := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound (show (subgroupOrbits V sizes A consts).r s t from h)

def constrainedConcrete : ConstrainedSystem (State V sizes A) where
  toSystem := m.concrete
  initSafe s := evalForm m.ops (liftState consts m.ops s) (liftState consts m.ops s) emptyEnv m.initObsForm
  constraint s := evalForm m.ops (liftState consts m.ops s) (liftState consts m.ops s) emptyEnv m.constraintForm
  actionConstraint s t := evalForm m.ops (liftState consts m.ops s) (liftState consts m.ops t) emptyEnv m.actionConstraintForm
  actionSafe s t := evalForm m.ops (liftState consts m.ops s) (liftState consts m.ops t) emptyEnv m.actionObsForm

theorem initSafe_rename {p : GroupPerm sizes} (hp : fixesConsts consts p = true) (s : State V sizes A) :
    m.constrainedConcrete.initSafe (renameState p s) ↔ m.constrainedConcrete.initSafe s :=
  m.evalForm_subgroup_rename hp s s m.initObsForm

theorem constraint_rename {p : GroupPerm sizes} (hp : fixesConsts consts p = true) (s : State V sizes A) :
    m.constrainedConcrete.constraint (renameState p s) ↔ m.constrainedConcrete.constraint s :=
  m.evalForm_subgroup_rename hp s s m.constraintForm

theorem actionConstraint_rename {p : GroupPerm sizes} (hp : fixesConsts consts p = true) (s t : State V sizes A) :
    m.constrainedConcrete.actionConstraint (renameState p s) (renameState p t) ↔
      m.constrainedConcrete.actionConstraint s t :=
  m.evalForm_subgroup_rename hp s t m.actionConstraintForm

theorem actionSafe_rename {p : GroupPerm sizes} (hp : fixesConsts consts p = true) (s t : State V sizes A) :
    m.constrainedConcrete.actionSafe (renameState p s) (renameState p t) ↔
      m.constrainedConcrete.actionSafe s t :=
  m.evalForm_subgroup_rename hp s t m.actionObsForm

def constrainedReduced : ConstrainedSystem (Quotient (subgroupOrbits V sizes A consts)) where
  toSystem := m.reduced
  initSafe a := Quotient.liftOn a m.constrainedConcrete.initSafe (by
    rintro s t ⟨p, hp, rfl⟩
    exact propext (m.initSafe_rename hp s).symm)
  constraint a := Quotient.liftOn a m.constrainedConcrete.constraint (by
    rintro s t ⟨p, hp, rfl⟩
    exact propext (m.constraint_rename hp s).symm)
  actionConstraint a b := ∃ s t, project consts s = a ∧ m.concrete.next s t ∧
    m.constrainedConcrete.actionConstraint s t ∧ project consts t = b
  actionSafe a b := ∀ s t, project consts s = a → project consts t = b → m.concrete.next s t →
    m.constrainedConcrete.actionSafe s t

theorem constrained_certificate :
    ConstrainedCertificate m.constrainedConcrete m.constrainedReduced (project consts) := by
  refine ⟨m.certificate.initial, m.certificate.next, m.certificate.observe, fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_⟩
  · intro s a
    constructor
    · rintro ⟨_, hc, x, y, hx, hxy, hac, hy⟩
      obtain ⟨p, hp, hpx⟩ := Quotient.exact hx
      let t := renameState p y
      have hnext : m.concrete.next s t := by
        have h := (m.next_rename hp x y).mpr hxy
        rwa [hpx] at h
      have hact : m.constrainedConcrete.actionConstraint s t := by
        have h := (m.actionConstraint_rename hp x y).mpr hac
        rwa [hpx] at h
      have hpt : project consts t = a := (project_rename hp y).trans hy
      have hct : m.constrainedConcrete.constraint t := by
        change m.constrainedReduced.constraint (project consts t)
        rw [hpt]
        exact hc
      exact ⟨t, hnext, hct, hact, hpt⟩
    · rintro ⟨t, hn, hc, hac, rfl⟩
      exact ⟨⟨s, t, rfl, hn, rfl⟩, hc, ⟨s, t, rfl, hn, hac, rfl⟩⟩
  · intro s a
    constructor
    · intro h _ x y hx hy hxy
      obtain ⟨p, hp, hpx⟩ := Quotient.exact hx
      let t := renameState p y
      have hnext : m.concrete.next s t := by
        have hn := (m.next_rename hp x y).mpr hxy
        rwa [hpx] at hn
      have hpt : project consts t = a := (project_rename hp y).trans hy
      have has := h t hnext hpt
      have hrew := (m.actionSafe_rename hp x y).mp
      rw [hpx] at hrew
      exact hrew has
    · intro h t hst hpt
      exact h ⟨s, t, rfl, hst, hpt⟩ s t rfl hpt hst
end Model

end

mutual
def constValSort {d : Nat} {sizes : Fin d → Nat} (groupIsInt : Fin d → Bool) : ConstVal sizes → SortTy d
  | .atom id => .atomLit id
  | .key k => .key k.1
  | .seq xs =>
      let ts := constValListSort groupIsInt xs
      if ts.any SortTy.isTop then .top else .tup ts
  | .set xs =>
      let e := (constValListSort groupIsInt xs).foldl (sortJoin groupIsInt) .bot
      if e.isTop then .top else .set e
  | .fn ps =>
      match ps with
      | [] => .fn .bot .bot
      | _ =>
          match constValRecFieldsSort groupIsInt ps with
          | some fs => if fs.any (fun (_, v) => v.isTop) then .top else .record fs
          | none =>
              let (dm, rn) := constValPairsSort groupIsInt ps
              if dm.isTop || rn.isTop then .top else .fn dm rn

def constValListSort {d : Nat} {sizes : Fin d → Nat} (groupIsInt : Fin d → Bool) : List (ConstVal sizes) → List (SortTy d)
  | [] => []
  | x :: xs => constValSort groupIsInt x :: constValListSort groupIsInt xs

def constValRecFieldsSort {d : Nat} {sizes : Fin d → Nat} (groupIsInt : Fin d → Bool) :
    List (ConstVal sizes × ConstVal sizes) → Option (List (Nat × SortTy d))
  | [] => some []
  | (.atom fid, v) :: ps =>
      match constValRecFieldsSort groupIsInt ps with
      | some rest => some ((fid, constValSort groupIsInt v) :: rest)
      | none => none
  | _ :: _ => none

def constValPairsSort {d : Nat} {sizes : Fin d → Nat} (groupIsInt : Fin d → Bool) :
    List (ConstVal sizes × ConstVal sizes) → SortTy d × SortTy d
  | [] => (.bot, .bot)
  | (k, v) :: ps =>
      let (dm, rn) := constValPairsSort groupIsInt ps
      (sortJoin groupIsInt (constValSort groupIsInt k) dm, sortJoin groupIsInt (constValSort groupIsInt v) rn)
end

def extVarSort {d : Nat} {sizes : Fin d → Nat} {V : Type}
    (groupIsInt : Fin d → Bool) (varSort : V → SortTy d) (consts : List (ConstVal sizes)) :
    V ⊕ Fin consts.length → SortTy d
  | .inl v => varSort v
  | .inr i => constValSort groupIsInt consts[i]

def checkSubgroupModelSorts {d : Nat} {sizes : Fin d → Nat} {V : Type}
    (groupIsInt : Fin d → Bool) (atomPos : Nat → Option Nat) (varSort : V → SortTy d) (consts : List (ConstVal sizes))
    (initForm nextForm obsForm initObsForm constraintForm actionConstraintForm actionObsForm : Form d (V ⊕ Fin consts.length)) : Bool :=
  consts.all (fun c => !(constValSort groupIsInt c).isTop) &&
  checkModelSorts groupIsInt atomPos (extVarSort groupIsInt varSort consts)
    initForm nextForm obsForm initObsForm constraintForm actionConstraintForm actionObsForm

end TlxOptimization.SubgroupSymRule

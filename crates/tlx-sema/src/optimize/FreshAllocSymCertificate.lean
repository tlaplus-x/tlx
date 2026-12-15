/- Injective-memo fresh-slot allocator CHOOSE orbit symmetry and optional
inductively reconstructible tuple VIEW quotient, built directly over
`ChooseSymPrelude.lean`, `EquivSymCertificate.lean` (`EquivRule`),
`OrbitQuotient.lean`, and `SubgroupSymCertificate.lean` (`SubgroupSymRule`).

Every pure expression, recursive map walk, guard, update, constraint, and
observation is represented directly as `EquivRule.Expr` / `EquivRule.Form` /
`EquivRule.SetPred` over `SubgroupSymRule.liftState consts ops s` — zero
parallel expression/formula AST.

Order-dependent fresh-slot allocation (`allocKey`: memo hit if unique key maps
to `v`, else `ChooseSymPrelude.chooseMinBy` over free `emptyAtom` slots using
an arbitrary universally quantified `valRank`) is proved to induce an orbit
simulation under `G = constSubgroup consts` (containing all transpositions on
the allocator sort `gAlloc` paired with constant-stabilizing automorphisms on
other sorts) via the inductive invariant:
  1. `tblTotal`: `tblVar` is a single-valued total function on `gAlloc`,
  2. `tblInj`: non-`emptyAtom` entries of `tblVar` are injective,
  3. `freeSwap`: transposing any two `emptyAtom` keys of `gAlloc` fixes the
     entire state `s`,
  4. `mapDefaultsHold` / `elemFixedHold`: auxiliary maps preserve free-key
     defaults and set-valued containers hold free-swap-fixed elements,
  5. Optional `tblWitnessed` / `lastValid`: when a tuple `VIEW` omits `tblVar`
     and/or an emptiness-sentinel variable `lastVar`, `tblVar` is inductively
     uniquely reconstructed from retained witness maps/sets and `lastVar` is
     observed solely via emptiness / sort membership.

All structural preconditions are discharged decidably by `checkModel = true`,
and the quotient is lifted back to the unrestricted concrete system via
`ChooseSymPrelude.restrictSystem` and `ChooseSymPrelude.restrictConstrained`
using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only. -/
set_option autoImplicit false
namespace TlxOptimization.FreshAllocSymRule
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open TlxOptimization EquivRule SubgroupSymRule

/-! ### Section 1: Decidable syntax helpers & swap permutations -/

abbrev ExtVar (V : Type) (cLen : Nat) := V ⊕ Fin cLen

def singleMask {d : Nat} (g : Fin d) : GroupMask d := fun g' => g' == g

def swapFin {n : Nat} (a b : Fin n) : Permutation (Fin n) where
  toFun i := if i = a then b else if i = b then a else i
  invFun i := if i = a then b else if i = b then a else i
  left i := by
    by_cases ha : i = a
    · subst ha
      by_cases hab : b = i <;> simp [hab]
    · by_cases hb : i = b
      · subst hb
        simp [ha]
      · simp [ha, hb]
  right i := by
    by_cases ha : i = a
    · subst ha
      by_cases hab : b = i <;> simp [hab]
    · by_cases hb : i = b
      · subst hb
        simp [ha]
      · simp [ha, hb]

def swapPerm {d : Nat} {sizes : Fin d → Nat} (g0 : Fin d) (a b : Fin (sizes g0)) :
    GroupPerm sizes :=
  fun g => if h : g = g0 then h ▸ swapFin a b else Permutation.identity

theorem swapPerm_toFun_eq {d : Nat} {sizes : Fin d → Nat} (g0 : Fin d)
    (a b i : Fin (sizes g0)) :
    (swapPerm g0 a b).toFun ⟨g0, i⟩ = ⟨g0, if i = a then b else if i = b then a else i⟩ := by
  simp [swapPerm, GroupPerm.toFun, swapFin]

theorem swapPerm_toFun_left {d : Nat} {sizes : Fin d → Nat} (g0 : Fin d)
    (a b : Fin (sizes g0)) :
    (swapPerm g0 a b).toFun ⟨g0, a⟩ = ⟨g0, b⟩ := by
  simp [swapPerm_toFun_eq]

theorem swapPerm_toFun_right {d : Nat} {sizes : Fin d → Nat} (g0 : Fin d)
    (a b : Fin (sizes g0)) :
    (swapPerm g0 a b).toFun ⟨g0, b⟩ = ⟨g0, a⟩ := by
  rw [swapPerm_toFun_eq]
  by_cases h : b = a <;> simp [h]

theorem swapPerm_toFun_other {d : Nat} {sizes : Fin d → Nat} (g0 : Fin d)
    (a b i : Fin (sizes g0)) (ha : i ≠ a) (hb : i ≠ b) :
    (swapPerm g0 a b).toFun ⟨g0, i⟩ = ⟨g0, i⟩ := by
  simp [swapPerm_toFun_eq, ha, hb]

theorem swapPerm_toFun_other_sort {d : Nat} {sizes : Fin d → Nat} (g0 : Fin d)
    (a b : Fin (sizes g0)) {g : Fin d} (hg : g ≠ g0) (i : Fin (sizes g)) :
    (swapPerm g0 a b).toFun ⟨g, i⟩ = ⟨g, i⟩ := by
  simp [swapPerm, GroupPerm.toFun, hg, Permutation.identity]

theorem swapPerm_toFun_key_ne {d : Nat} {sizes : Fin d → Nat} (g0 : Fin d)
    (a b : Fin (sizes g0)) (k : Key sizes)
    (ha : k ≠ ⟨g0, a⟩) (hb : k ≠ ⟨g0, b⟩) :
    (swapPerm g0 a b).toFun k = k := by
  rcases k with ⟨g, i⟩
  by_cases hg : g = g0
  · subst hg
    exact swapPerm_toFun_other g a b i (fun h => ha (by subst h; rfl)) (fun h => hb (by subst h; rfl))
  · exact swapPerm_toFun_other_sort g0 a b hg i

mutual
def rawFreeOfSort {d : Nat} {sizes : Fin d → Nat} {α : Type} (g0 : Fin d) :
    RawVal (Key sizes) α → Bool
  | .err => true
  | .atom _ => true
  | .key k => k.1 != g0
  | .seq xs => rawListFreeOfSort g0 xs
  | .set xs => rawListFreeOfSort g0 xs
  | .fn ps => rawPairsFreeOfSort g0 ps

def rawListFreeOfSort {d : Nat} {sizes : Fin d → Nat} {α : Type} (g0 : Fin d) :
    List (RawVal (Key sizes) α) → Bool
  | [] => true
  | x :: xs => rawFreeOfSort g0 x && rawListFreeOfSort g0 xs

def rawPairsFreeOfSort {d : Nat} {sizes : Fin d → Nat} {α : Type} (g0 : Fin d) :
    List (RawVal (Key sizes) α × RawVal (Key sizes) α) → Bool
  | [] => true
  | (k, v) :: ps => rawFreeOfSort g0 k && rawFreeOfSort g0 v && rawPairsFreeOfSort g0 ps
end

mutual
theorem renameRaw_swapPerm_of_free {d : Nat} {sizes : Fin d → Nat} {α : Type}
    (g0 : Fin d) (a b : Fin (sizes g0)) :
    ∀ (r : RawVal (Key sizes) α), rawFreeOfSort g0 r = true →
      renameRaw (swapPerm g0 a b) r = r
  | .err, _ => rfl
  | .atom _, _ => rfl
  | .key ⟨g, i⟩, h => by
    have hne : g ≠ g0 := by
      simp only [rawFreeOfSort, bne_iff_ne, ne_eq] at h
      exact h
    simp only [renameRaw, swapPerm_toFun_other_sort g0 a b hne i]
  | .seq xs, h => congrArg RawVal.seq (renameRawList_swapPerm_of_free g0 a b xs h)
  | .set xs, h => congrArg RawVal.set (renameRawList_swapPerm_of_free g0 a b xs h)
  | .fn ps, h => congrArg RawVal.fn (renameRawPairs_swapPerm_of_free g0 a b ps h)

theorem renameRawList_swapPerm_of_free {d : Nat} {sizes : Fin d → Nat} {α : Type}
    (g0 : Fin d) (a b : Fin (sizes g0)) :
    ∀ (xs : List (RawVal (Key sizes) α)), rawListFreeOfSort g0 xs = true →
      renameRawList (swapPerm g0 a b) xs = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [rawListFreeOfSort, Bool.and_eq_true] at h
    simp only [renameRawList, renameRaw_swapPerm_of_free g0 a b x h.1,
               renameRawList_swapPerm_of_free g0 a b xs h.2]

theorem renameRawPairs_swapPerm_of_free {d : Nat} {sizes : Fin d → Nat} {α : Type}
    (g0 : Fin d) (a b : Fin (sizes g0)) :
    ∀ (ps : List (RawVal (Key sizes) α × RawVal (Key sizes) α)), rawPairsFreeOfSort g0 ps = true →
      renameRawPairs (swapPerm g0 a b) ps = ps
  | [], _ => rfl
  | (k, v) :: ps, h => by
    simp only [rawPairsFreeOfSort, Bool.and_eq_true] at h
    simp only [renameRawPairs, renameRaw_swapPerm_of_free g0 a b k h.1.1,
               renameRaw_swapPerm_of_free g0 a b v h.1.2,
               renameRawPairs_swapPerm_of_free g0 a b ps h.2]
end

def constsFreeOfSort {d : Nat} {sizes : Fin d → Nat}
    (g0 : Fin d) (consts : List (ConstVal sizes)) : Bool :=
  consts.all (rawFreeOfSort g0)

theorem fixesConsts_swapPerm {d : Nat} {sizes : Fin d → Nat}
    {consts : List (ConstVal sizes)} {g0 : Fin d}
    (hfree : constsFreeOfSort g0 consts = true) (a b : Fin (sizes g0)) :
    fixesConsts consts (swapPerm g0 a b) = true := by
  simp only [fixesConsts, List.all_eq_true]
  intro c hc
  have hcf := (List.all_eq_true.mp hfree) c hc
  rw [renameRaw_swapPerm_of_free g0 a b c hcf]
  exact rawEqb_refl c

/-! ### Section 2: Shifting, structural equality, & syntactic checkers on `EquivRule` -/

mutual
def shiftExprAux {d : Nat} {V : Type} (delta cutoff : Nat) : Expr d V → Expr d V
  | .err => .err
  | .atom id => .atom id
  | .var v => .var v
  | .primeVar v => .primeVar v
  | .localVar idx => .localVar (if idx < cutoff then idx else idx + delta)
  | .groupSet m => .groupSet m
  | .seqLit es => .seqLit (shiftExprListAux delta cutoff es)
  | .setEnum es => .setEnum (shiftExprListAux delta cutoff es)
  | .recLit fs => .recLit (shiftRecFieldsAux delta cutoff fs)
  | .colonGt k v => .colonGt (shiftExprAux delta cutoff k) (shiftExprAux delta cutoff v)
  | .atAt f g => .atAt (shiftExprAux delta cutoff f) (shiftExprAux delta cutoff g)
  | .fnApp f a => .fnApp (shiftExprAux delta cutoff f) (shiftExprAux delta cutoff a)
  | .domain f => .domain (shiftExprAux delta cutoff f)
  | .except b k r => .except (shiftExprAux delta cutoff b) (shiftExprAux delta cutoff k) (shiftExprAux delta (cutoff + 1) r)
  | .fnConstruct dm bd => .fnConstruct (shiftExprAux delta cutoff dm) (shiftExprAux delta (cutoff + 1) bd)
  | .setFilter dm p => .setFilter (shiftExprAux delta cutoff dm) (shiftFormAux delta (cutoff + 1) p)
  | .setMap dm bd => .setMap (shiftExprAux delta cutoff dm) (shiftExprAux delta (cutoff + 1) bd)
  | .cup a b => .cup (shiftExprAux delta cutoff a) (shiftExprAux delta cutoff b)
  | .cap a b => .cap (shiftExprAux delta cutoff a) (shiftExprAux delta cutoff b)
  | .setMinus a b => .setMinus (shiftExprAux delta cutoff a) (shiftExprAux delta cutoff b)
  | .union s => .union (shiftExprAux delta cutoff s)
  | .powerset s => .powerset (shiftExprAux delta cutoff s)
  | .cartesian es => .cartesian (shiftExprListAux delta cutoff es)
  | .fnSet dm rn => .fnSet (shiftExprAux delta cutoff dm) (shiftExprAux delta cutoff rn)
  | .recSet fs => .recSet (shiftRecFieldsAux delta cutoff fs)
  | .card s => .card (shiftExprAux delta cutoff s)
  | .len s => .len (shiftExprAux delta cutoff s)
  | .head s => .head (shiftExprAux delta cutoff s)
  | .tail s => .tail (shiftExprAux delta cutoff s)
  | .append s e => .append (shiftExprAux delta cutoff s) (shiftExprAux delta cutoff e)
  | .concat a b => .concat (shiftExprAux delta cutoff a) (shiftExprAux delta cutoff b)
  | .subseq s lo hi => .subseq (shiftExprAux delta cutoff s) (shiftExprAux delta cutoff lo) (shiftExprAux delta cutoff hi)
  | .selectSeq s p => .selectSeq (shiftExprAux delta cutoff s) (shiftFormAux delta (cutoff + 1) p)
  | .foldSeq r od s b st => .foldSeq r od (shiftExprAux delta cutoff s) (shiftExprAux delta cutoff b) (shiftExprAux delta (cutoff + 2) st)
  | .foldSetAC op dm b e => .foldSetAC op (shiftExprAux delta cutoff dm) (shiftExprAux delta cutoff b) (shiftExprAux delta (cutoff + 1) e)
  | .copiesIn e b => .copiesIn (shiftExprAux delta cutoff e) (shiftExprAux delta cutoff b)
  | .bagCup a b => .bagCup (shiftExprAux delta cutoff a) (shiftExprAux delta cutoff b)
  | .bagDiff a b => .bagDiff (shiftExprAux delta cutoff a) (shiftExprAux delta cutoff b)
  | .bagUnion s => .bagUnion (shiftExprAux delta cutoff s)
  | .bagCard b => .bagCard (shiftExprAux delta cutoff b)
  | .bagOfAll b f => .bagOfAll (shiftExprAux delta cutoff b) (shiftExprAux delta (cutoff + 1) f)
  | .foldBag op b bs => .foldBag op (shiftExprAux delta cutoff b) (shiftExprAux delta cutoff bs)
  | .ite c y n => .ite (shiftFormAux delta cutoff c) (shiftExprAux delta cutoff y) (shiftExprAux delta cutoff n)
  | .letBind v bd => .letBind (shiftExprAux delta cutoff v) (shiftExprAux delta (cutoff + 1) bd)
  | .ofForm f => .ofForm (shiftFormAux delta cutoff f)
  | .atomOp id args => .atomOp id (shiftExprListAux delta cutoff args)
  | .atomSetOp id args => .atomSetOp id (shiftExprListAux delta cutoff args)
  | .atomSetAgg id s => .atomSetAgg id (shiftExprAux delta cutoff s)
  | .atomChoose dm p => .atomChoose (shiftExprAux delta cutoff dm) (shiftFormAux delta (cutoff + 1) p)
  | .chooseKeyFree dm p => .chooseKeyFree (shiftExprAux delta cutoff dm) (shiftFormAux delta (cutoff + 1) p)
  | .fixSet b i st => .fixSet b (shiftExprAux delta cutoff i) (shiftExprAux delta (cutoff + 1) st)
  | .iterRec fu i c st bs =>
      .iterRec fu (shiftExprAux delta cutoff i) (shiftFormAux delta (cutoff + 1) c)
        (shiftExprAux delta (cutoff + 1) st) (shiftExprAux delta (cutoff + 1) bs)
  | .letRec fu i bd => .letRec fu (shiftExprAux delta cutoff i) (shiftExprAux delta (cutoff + 1) bd)
  | .recCall a => .recCall (shiftExprAux delta cutoff a)

def shiftExprListAux {d : Nat} {V : Type} (delta cutoff : Nat) : List (Expr d V) → List (Expr d V)
  | [] => []
  | e :: es => shiftExprAux delta cutoff e :: shiftExprListAux delta cutoff es

def shiftRecFieldsAux {d : Nat} {V : Type} (delta cutoff : Nat) : List (Nat × Expr d V) → List (Nat × Expr d V)
  | [] => []
  | (fid, e) :: fs => (fid, shiftExprAux delta cutoff e) :: shiftRecFieldsAux delta cutoff fs

def shiftFormAux {d : Nat} {V : Type} (delta cutoff : Nat) : Form d V → Form d V
  | .truth b => .truth b
  | .ofExpr e => .ofExpr (shiftExprAux delta cutoff e)
  | .eq a b => .eq (shiftExprAux delta cutoff a) (shiftExprAux delta cutoff b)
  | .mem e s => .mem (shiftExprAux delta cutoff e) (shiftSetPredAux delta cutoff s)
  | .subsetEq a s => .subsetEq (shiftExprAux delta cutoff a) (shiftSetPredAux delta cutoff s)
  | .isFiniteSet e => .isFiniteSet (shiftExprAux delta cutoff e)
  | .isABag b => .isABag (shiftExprAux delta cutoff b)
  | .bagIn e b => .bagIn (shiftExprAux delta cutoff e) (shiftExprAux delta cutoff b)
  | .sqSubseteq a b => .sqSubseteq (shiftExprAux delta cutoff a) (shiftExprAux delta cutoff b)
  | .conj a b => .conj (shiftFormAux delta cutoff a) (shiftFormAux delta cutoff b)
  | .disj a b => .disj (shiftFormAux delta cutoff a) (shiftFormAux delta cutoff b)
  | .neg a => .neg (shiftFormAux delta cutoff a)
  | .impl a b => .impl (shiftFormAux delta cutoff a) (shiftFormAux delta cutoff b)
  | .iff a b => .iff (shiftFormAux delta cutoff a) (shiftFormAux delta cutoff b)
  | .ite c y n => .ite (shiftFormAux delta cutoff c) (shiftFormAux delta cutoff y) (shiftFormAux delta cutoff n)
  | .letBind v bd => .letBind (shiftExprAux delta cutoff v) (shiftFormAux delta (cutoff + 1) bd)
  | .all dm bd => .all (shiftSetPredAux delta cutoff dm) (shiftFormAux delta (cutoff + 1) bd)
  | .some dm bd => .some (shiftSetPredAux delta cutoff dm) (shiftFormAux delta (cutoff + 1) bd)
  | .atomRel id args => .atomRel id (shiftExprListAux delta cutoff args)

def shiftSetPredAux {d : Nat} {V : Type} (delta cutoff : Nat) : SetPred d V → SetPred d V
  | .expr e => .expr (shiftExprAux delta cutoff e)
  | .atomPred id => .atomPred id
  | .group m => .group m
  | .enum es => .enum (shiftExprListAux delta cutoff es)
  | .cup a b => .cup (shiftSetPredAux delta cutoff a) (shiftSetPredAux delta cutoff b)
  | .cap a b => .cap (shiftSetPredAux delta cutoff a) (shiftSetPredAux delta cutoff b)
  | .diff a b => .diff (shiftSetPredAux delta cutoff a) (shiftSetPredAux delta cutoff b)
  | .subset p => .subset (shiftSetPredAux delta cutoff p)
  | .seq p => .seq (shiftSetPredAux delta cutoff p)
  | .times ps => .times (shiftSetPredListAux delta cutoff ps)
  | .fnSet a b => .fnSet (shiftSetPredAux delta cutoff a) (shiftSetPredAux delta cutoff b)
  | .recSet fs => .recSet (shiftRecSetFieldsAux delta cutoff fs)
  | .filter dm p => .filter (shiftSetPredAux delta cutoff dm) (shiftFormAux delta (cutoff + 1) p)

def shiftSetPredListAux {d : Nat} {V : Type} (delta cutoff : Nat) : List (SetPred d V) → List (SetPred d V)
  | [] => []
  | p :: ps => shiftSetPredAux delta cutoff p :: shiftSetPredListAux delta cutoff ps

def shiftRecSetFieldsAux {d : Nat} {V : Type} (delta cutoff : Nat) : List (Nat × SetPred d V) → List (Nat × SetPred d V)
  | [] => []
  | (fid, p) :: fs => (fid, shiftSetPredAux delta cutoff p) :: shiftRecSetFieldsAux delta cutoff fs
end

def shiftExpr {d : Nat} {V : Type} (delta : Nat) (e : Expr d V) : Expr d V :=
  shiftExprAux delta 0 e

def shiftForm {d : Nat} {V : Type} (delta : Nat) (f : Form d V) : Form d V :=
  shiftFormAux delta 0 f

def maskEqb {d : Nat} (m1 m2 : GroupMask d) : Bool :=
  (List.finRange d).all (fun g => m1 g == m2 g)

theorem maskEqb_sound {d : Nat} {m1 m2 : GroupMask d} (h : maskEqb m1 m2 = true) : m1 = m2 := by
  funext g
  have hg := (List.all_eq_true.mp h) g (List.mem_finRange g)
  exact beq_iff_eq.mp hg

def acOpEqb : ACOp → ACOp → Bool
  | .intAdd, .intAdd => true
  | .intMul, .intMul => true
  | .intMax, .intMax => true
  | .intMin, .intMin => true
  | .setCup, .setCup => true
  | .setCap, .setCap => true
  | .boolAnd, .boolAnd => true
  | .boolOr, .boolOr => true
  | _, _ => false

theorem acOpEqb_sound {a b : ACOp} (h : acOpEqb a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

mutual
def exprEqb {d : Nat} {V : Type} [BEq V] : Expr d V → Expr d V → Bool
  | .err, b => match b with | .err => true | _ => false
  | .atom a, b => match b with | .atom b => a == b | _ => false
  | .var a, b => match b with | .var b => a == b | _ => false
  | .primeVar a, b => match b with | .primeVar b => a == b | _ => false
  | .localVar a, b => match b with | .localVar b => a == b | _ => false
  | .groupSet m1, b => match b with | .groupSet m2 => maskEqb m1 m2 | _ => false
  | .seqLit a, b => match b with | .seqLit b => exprListEqb a b | _ => false
  | .setEnum a, b => match b with | .setEnum b => exprListEqb a b | _ => false
  | .recLit a, b => match b with | .recLit b => recFieldsEqb a b | _ => false
  | .colonGt a1 a2, b => match b with | .colonGt b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .atAt a1 a2, b => match b with | .atAt b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .fnApp a1 a2, b => match b with | .fnApp b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .domain a, b => match b with | .domain b => exprEqb a b | _ => false
  | .except a1 a2 a3, b => match b with | .except b1 b2 b3 => exprEqb a1 b1 && exprEqb a2 b2 && exprEqb a3 b3 | _ => false
  | .fnConstruct a1 a2, b => match b with | .fnConstruct b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .setFilter a1 a2, b => match b with | .setFilter b1 b2 => exprEqb a1 b1 && formEqb a2 b2 | _ => false
  | .setMap a1 a2, b => match b with | .setMap b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .cup a1 a2, b => match b with | .cup b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .cap a1 a2, b => match b with | .cap b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .setMinus a1 a2, b => match b with | .setMinus b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .union a, b => match b with | .union b => exprEqb a b | _ => false
  | .powerset a, b => match b with | .powerset b => exprEqb a b | _ => false
  | .cartesian a, b => match b with | .cartesian b => exprListEqb a b | _ => false
  | .fnSet a1 a2, b => match b with | .fnSet b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .recSet a, b => match b with | .recSet b => recFieldsEqb a b | _ => false
  | .card a, b => match b with | .card b => exprEqb a b | _ => false
  | .len a, b => match b with | .len b => exprEqb a b | _ => false
  | .head a, b => match b with | .head b => exprEqb a b | _ => false
  | .tail a, b => match b with | .tail b => exprEqb a b | _ => false
  | .append a1 a2, b => match b with | .append b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .concat a1 a2, b => match b with | .concat b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .subseq a1 a2 a3, b => match b with | .subseq b1 b2 b3 => exprEqb a1 b1 && exprEqb a2 b2 && exprEqb a3 b3 | _ => false
  | .selectSeq a1 a2, b => match b with | .selectSeq b1 b2 => exprEqb a1 b1 && formEqb a2 b2 | _ => false
  | .foldSeq r1 o1 s1 b1 st1, b => match b with
      | .foldSeq r2 o2 s2 b2 st2 => r1 == r2 && o1 == o2 && exprEqb s1 s2 && exprEqb b1 b2 && exprEqb st1 st2
      | _ => false
  | .foldSetAC op1 d1 b1 e1, b => match b with
      | .foldSetAC op2 d2 b2 e2 => acOpEqb op1 op2 && exprEqb d1 d2 && exprEqb b1 b2 && exprEqb e1 e2
      | _ => false
  | .copiesIn a1 a2, b => match b with | .copiesIn b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .bagCup a1 a2, b => match b with | .bagCup b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .bagDiff a1 a2, b => match b with | .bagDiff b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .bagUnion a, b => match b with | .bagUnion b => exprEqb a b | _ => false
  | .bagCard a, b => match b with | .bagCard b => exprEqb a b | _ => false
  | .bagOfAll a1 a2, b => match b with | .bagOfAll b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .foldBag op1 a1 a2, b => match b with | .foldBag op2 b1 b2 => acOpEqb op1 op2 && exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .ite c1 y1 n1, b => match b with | .ite c2 y2 n2 => formEqb c1 c2 && exprEqb y1 y2 && exprEqb n1 n2 | _ => false
  | .letBind a1 a2, b => match b with | .letBind b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .ofForm a, b => match b with | .ofForm b => formEqb a b | _ => false
  | .atomOp i1 a1, b => match b with | .atomOp i2 a2 => i1 == i2 && exprListEqb a1 a2 | _ => false
  | .atomSetOp i1 a1, b => match b with | .atomSetOp i2 a2 => i1 == i2 && exprListEqb a1 a2 | _ => false
  | .atomSetAgg i1 a1, b => match b with | .atomSetAgg i2 a2 => i1 == i2 && exprEqb a1 a2 | _ => false
  | .atomChoose a1 a2, b => match b with | .atomChoose b1 b2 => exprEqb a1 b1 && formEqb a2 b2 | _ => false
  | .chooseKeyFree a1 a2, b => match b with | .chooseKeyFree b1 b2 => exprEqb a1 b1 && formEqb a2 b2 | _ => false
  | .fixSet k1 i1 s1, b => match b with | .fixSet k2 i2 s2 => k1 == k2 && exprEqb i1 i2 && exprEqb s1 s2 | _ => false
  | .iterRec f1 i1 c1 s1 b1, b => match b with
      | .iterRec f2 i2 c2 s2 b2 => f1 == f2 && exprEqb i1 i2 && formEqb c1 c2 && exprEqb s1 s2 && exprEqb b1 b2
      | _ => false
  | .letRec f1 i1 b1, b => match b with | .letRec f2 i2 b2 => f1 == f2 && exprEqb i1 i2 && exprEqb b1 b2 | _ => false
  | .recCall a, b => match b with | .recCall b => exprEqb a b | _ => false

def exprListEqb {d : Nat} {V : Type} [BEq V] : List (Expr d V) → List (Expr d V) → Bool
  | [], [] => true
  | a :: as, b :: bs => exprEqb a b && exprListEqb as bs
  | _, _ => false

def recFieldsEqb {d : Nat} {V : Type} [BEq V] : List (Nat × Expr d V) → List (Nat × Expr d V) → Bool
  | [], [] => true
  | (i1, a) :: as, (i2, b) :: bs => i1 == i2 && exprEqb a b && recFieldsEqb as bs
  | _, _ => false

def formEqb {d : Nat} {V : Type} [BEq V] : Form d V → Form d V → Bool
  | .truth a, b => match b with | .truth b => a == b | _ => false
  | .ofExpr a, b => match b with | .ofExpr b => exprEqb a b | _ => false
  | .eq a1 a2, b => match b with | .eq b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .mem a1 a2, b => match b with | .mem b1 b2 => exprEqb a1 b1 && setPredEqb a2 b2 | _ => false
  | .subsetEq a1 a2, b => match b with | .subsetEq b1 b2 => exprEqb a1 b1 && setPredEqb a2 b2 | _ => false
  | .isFiniteSet a, b => match b with | .isFiniteSet b => exprEqb a b | _ => false
  | .isABag a, b => match b with | .isABag b => exprEqb a b | _ => false
  | .bagIn a1 a2, b => match b with | .bagIn b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .sqSubseteq a1 a2, b => match b with | .sqSubseteq b1 b2 => exprEqb a1 b1 && exprEqb a2 b2 | _ => false
  | .conj a1 a2, b => match b with | .conj b1 b2 => formEqb a1 b1 && formEqb a2 b2 | _ => false
  | .disj a1 a2, b => match b with | .disj b1 b2 => formEqb a1 b1 && formEqb a2 b2 | _ => false
  | .neg a, b => match b with | .neg b => formEqb a b | _ => false
  | .impl a1 a2, b => match b with | .impl b1 b2 => formEqb a1 b1 && formEqb a2 b2 | _ => false
  | .iff a1 a2, b => match b with | .iff b1 b2 => formEqb a1 b1 && formEqb a2 b2 | _ => false
  | .ite c1 y1 n1, b => match b with | .ite c2 y2 n2 => formEqb c1 c2 && formEqb y1 y2 && formEqb n1 n2 | _ => false
  | .letBind a1 a2, b => match b with | .letBind b1 b2 => exprEqb a1 b1 && formEqb a2 b2 | _ => false
  | .all a1 a2, b => match b with | .all b1 b2 => setPredEqb a1 b1 && formEqb a2 b2 | _ => false
  | .some a1 a2, b => match b with | .some b1 b2 => setPredEqb a1 b1 && formEqb a2 b2 | _ => false
  | .atomRel i1 a1, b => match b with | .atomRel i2 a2 => i1 == i2 && exprListEqb a1 a2 | _ => false

def setPredEqb {d : Nat} {V : Type} [BEq V] : SetPred d V → SetPred d V → Bool
  | .expr a, b => match b with | .expr b => exprEqb a b | _ => false
  | .atomPred a, b => match b with | .atomPred b => a == b | _ => false
  | .group m1, b => match b with | .group m2 => maskEqb m1 m2 | _ => false
  | .enum a, b => match b with | .enum b => exprListEqb a b | _ => false
  | .cup a1 a2, b => match b with | .cup b1 b2 => setPredEqb a1 b1 && setPredEqb a2 b2 | _ => false
  | .cap a1 a2, b => match b with | .cap b1 b2 => setPredEqb a1 b1 && setPredEqb a2 b2 | _ => false
  | .diff a1 a2, b => match b with | .diff b1 b2 => setPredEqb a1 b1 && setPredEqb a2 b2 | _ => false
  | .subset a, b => match b with | .subset b => setPredEqb a b | _ => false
  | .seq a, b => match b with | .seq b => setPredEqb a b | _ => false
  | .times a, b => match b with | .times b => setPredListEqb a b | _ => false
  | .fnSet a1 a2, b => match b with | .fnSet b1 b2 => setPredEqb a1 b1 && setPredEqb a2 b2 | _ => false
  | .recSet a, b => match b with | .recSet b => recSetFieldsEqb a b | _ => false
  | .filter a1 a2, b => match b with | .filter b1 b2 => setPredEqb a1 b1 && formEqb a2 b2 | _ => false

def setPredListEqb {d : Nat} {V : Type} [BEq V] : List (SetPred d V) → List (SetPred d V) → Bool
  | [], [] => true
  | a :: as, b :: bs => setPredEqb a b && setPredListEqb as bs
  | _, _ => false

def recSetFieldsEqb {d : Nat} {V : Type} [BEq V] : List (Nat × SetPred d V) → List (Nat × SetPred d V) → Bool
  | [], [] => true
  | (i1, a) :: as, (i2, b) :: bs => i1 == i2 && setPredEqb a b && recSetFieldsEqb as bs
  | _, _ => false
end

set_option maxHeartbeats 400000 in
mutual
theorem exprEqb_sound {d : Nat} {V : Type} [DecidableEq V] :
    ∀ {a b : Expr d V}, exprEqb a b = true → a = b
  | .err, b, h => by unfold exprEqb at h; split at h <;> first | rfl | exact Bool.noConfusion h
  | .atom _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.atom (beq_iff_eq.mp h))
  | .var _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.var (beq_iff_eq.mp h))
  | .primeVar _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.primeVar (beq_iff_eq.mp h))
  | .localVar _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.localVar (beq_iff_eq.mp h))
  | .groupSet _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.groupSet (maskEqb_sound h))
  | .seqLit _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.seqLit (exprListEqb_sound h))
  | .setEnum _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.setEnum (exprListEqb_sound h))
  | .recLit _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.recLit (recFieldsEqb_sound h))
  | .colonGt _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .atAt _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .fnApp _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .domain _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.domain (exprEqb_sound h))
  | .except _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1.1, exprEqb_sound h.1.2, exprEqb_sound h.2])
  | .fnConstruct _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .setFilter _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, formEqb_sound h.2])
  | .setMap _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .cup _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .cap _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .setMinus _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .union _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.union (exprEqb_sound h))
  | .powerset _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.powerset (exprEqb_sound h))
  | .cartesian _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.cartesian (exprListEqb_sound h))
  | .fnSet _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .recSet _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.recSet (recFieldsEqb_sound h))
  | .card _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.card (exprEqb_sound h))
  | .len _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.len (exprEqb_sound h))
  | .head _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.head (exprEqb_sound h))
  | .tail _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.tail (exprEqb_sound h))
  | .append _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .concat _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .subseq _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1.1, exprEqb_sound h.1.2, exprEqb_sound h.2])
  | .selectSeq _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, formEqb_sound h.2])
  | .foldSeq _ _ _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [beq_iff_eq.mp h.1.1.1.1, beq_iff_eq.mp h.1.1.1.2, exprEqb_sound h.1.1.2, exprEqb_sound h.1.2, exprEqb_sound h.2])
  | .foldSetAC _ _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [acOpEqb_sound h.1.1.1, exprEqb_sound h.1.1.2, exprEqb_sound h.1.2, exprEqb_sound h.2])
  | .copiesIn _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .bagCup _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .bagDiff _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .bagUnion _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.bagUnion (exprEqb_sound h))
  | .bagCard _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.bagCard (exprEqb_sound h))
  | .bagOfAll _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .foldBag _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [acOpEqb_sound h.1.1, exprEqb_sound h.1.2, exprEqb_sound h.2])
  | .ite _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [formEqb_sound h.1.1, exprEqb_sound h.1.2, exprEqb_sound h.2])
  | .letBind _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .ofForm _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.ofForm (formEqb_sound h))
  | .atomOp _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [beq_iff_eq.mp h.1, exprListEqb_sound h.2])
  | .atomSetOp _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [beq_iff_eq.mp h.1, exprListEqb_sound h.2])
  | .atomSetAgg _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [beq_iff_eq.mp h.1, exprEqb_sound h.2])
  | .atomChoose _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, formEqb_sound h.2])
  | .chooseKeyFree _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, formEqb_sound h.2])
  | .fixSet _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [beq_iff_eq.mp h.1.1, exprEqb_sound h.1.2, exprEqb_sound h.2])
  | .iterRec _ _ _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [beq_iff_eq.mp h.1.1.1.1, exprEqb_sound h.1.1.1.2, formEqb_sound h.1.1.2, exprEqb_sound h.1.2, exprEqb_sound h.2])
  | .letRec _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [beq_iff_eq.mp h.1.1, exprEqb_sound h.1.2, exprEqb_sound h.2])
  | .recCall _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.recCall (exprEqb_sound h))

theorem exprListEqb_sound {d : Nat} {V : Type} [DecidableEq V] :
    ∀ {a b : List (Expr d V)}, exprListEqb a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [exprListEqb, Bool.and_eq_true] at h
    rw [exprEqb_sound h.1, exprListEqb_sound h.2]
  | [], _ :: _, h => by simp [exprListEqb] at h
  | _ :: _, [], h => by simp [exprListEqb] at h

theorem recFieldsEqb_sound {d : Nat} {V : Type} [DecidableEq V] :
    ∀ {a b : List (Nat × Expr d V)}, recFieldsEqb a b = true → a = b
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [recFieldsEqb, Bool.and_eq_true] at h
    rw [beq_iff_eq.mp h.1.1, exprEqb_sound h.1.2, recFieldsEqb_sound h.2]
  | [], _ :: _, h => by simp [recFieldsEqb] at h
  | _ :: _, [], h => by simp [recFieldsEqb] at h

theorem formEqb_sound {d : Nat} {V : Type} [DecidableEq V] :
    ∀ {a b : Form d V}, formEqb a b = true → a = b
  | .truth _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Form.truth (beq_iff_eq.mp h))
  | .ofExpr _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Form.ofExpr (exprEqb_sound h))
  | .eq _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .mem _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, setPredEqb_sound h.2])
  | .subsetEq _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, setPredEqb_sound h.2])
  | .isFiniteSet _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Form.isFiniteSet (exprEqb_sound h))
  | .isABag _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Form.isABag (exprEqb_sound h))
  | .bagIn _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .sqSubseteq _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, exprEqb_sound h.2])
  | .conj _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [formEqb_sound h.1, formEqb_sound h.2])
  | .disj _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [formEqb_sound h.1, formEqb_sound h.2])
  | .neg _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Form.neg (formEqb_sound h))
  | .impl _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [formEqb_sound h.1, formEqb_sound h.2])
  | .iff _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [formEqb_sound h.1, formEqb_sound h.2])
  | .ite _ _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [formEqb_sound h.1.1, formEqb_sound h.1.2, formEqb_sound h.2])
  | .letBind _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound h.1, formEqb_sound h.2])
  | .all _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [setPredEqb_sound h.1, formEqb_sound h.2])
  | .some _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [setPredEqb_sound h.1, formEqb_sound h.2])
  | .atomRel _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [beq_iff_eq.mp h.1, exprListEqb_sound h.2])

theorem setPredEqb_sound {d : Nat} {V : Type} [DecidableEq V] :
    ∀ {a b : SetPred d V}, setPredEqb a b = true → a = b
  | .expr _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg SetPred.expr (exprEqb_sound h))
  | .atomPred _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg SetPred.atomPred (beq_iff_eq.mp h))
  | .group _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg SetPred.group (maskEqb_sound h))
  | .enum _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg SetPred.enum (exprListEqb_sound h))
  | .cup _ _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [setPredEqb_sound h.1, setPredEqb_sound h.2])
  | .cap _ _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [setPredEqb_sound h.1, setPredEqb_sound h.2])
  | .diff _ _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [setPredEqb_sound h.1, setPredEqb_sound h.2])
  | .subset _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg SetPred.subset (setPredEqb_sound h))
  | .seq _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg SetPred.seq (setPredEqb_sound h))
  | .times _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg SetPred.times (setPredListEqb_sound h))
  | .fnSet _ _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [setPredEqb_sound h.1, setPredEqb_sound h.2])
  | .recSet _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg SetPred.recSet (recSetFieldsEqb_sound h))
  | .filter _ _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [setPredEqb_sound h.1, formEqb_sound h.2])

theorem setPredListEqb_sound {d : Nat} {V : Type} [DecidableEq V] :
    ∀ {a b : List (SetPred d V)}, setPredListEqb a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [setPredListEqb, Bool.and_eq_true] at h
    rw [setPredEqb_sound h.1, setPredListEqb_sound h.2]
  | [], _ :: _, h => by simp [setPredListEqb] at h
  | _ :: _, [], h => by simp [setPredListEqb] at h

theorem recSetFieldsEqb_sound {d : Nat} {V : Type} [DecidableEq V] :
    ∀ {a b : List (Nat × SetPred d V)}, recSetFieldsEqb a b = true → a = b
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [recSetFieldsEqb, Bool.and_eq_true] at h
    rw [beq_iff_eq.mp h.1.1, setPredEqb_sound h.1.2, recSetFieldsEqb_sound h.2]
  | [], _ :: _, h => by simp [recSetFieldsEqb] at h
  | _ :: _, [], h => by simp [recSetFieldsEqb] at h
end

/-! ### Section 3: Variable-occurrence, `lastIndiff`, & `freeOfSort` checkers -/

mutual
def exprNoVarPred {d : Nat} {V : Type} (bad : V → Bool) : Expr d V → Bool
  | .err | .atom _ | .localVar _ | .groupSet _ => true
  | .var v | .primeVar v => !bad v
  | .seqLit es | .setEnum es | .cartesian es | .atomOp _ es | .atomSetOp _ es => exprListNoVarPred bad es
  | .recLit fs | .recSet fs => recFieldsNoVarPred bad fs
  | .colonGt a b | .atAt a b | .fnApp a b | .fnConstruct a b | .setMap a b
  | .cup a b | .cap a b | .setMinus a b | .fnSet a b | .append a b | .concat a b
  | .copiesIn a b | .bagCup a b | .bagDiff a b | .bagOfAll a b | .foldBag _ a b
  | .letBind a b | .fixSet _ a b | .letRec _ a b => exprNoVarPred bad a && exprNoVarPred bad b
  | .domain a | .union a | .powerset a | .card a | .len a | .head a | .tail a
  | .bagUnion a | .bagCard a | .atomSetAgg _ a | .recCall a => exprNoVarPred bad a
  | .except a b c | .subseq a b c | .foldSetAC _ a b c =>
      exprNoVarPred bad a && exprNoVarPred bad b && exprNoVarPred bad c
  | .foldSeq _ _ a b c => exprNoVarPred bad a && exprNoVarPred bad b && exprNoVarPred bad c
  | .setFilter a p | .selectSeq a p | .atomChoose a p | .chooseKeyFree a p =>
      exprNoVarPred bad a && formNoVarPred bad p
  | .ite c y n => formNoVarPred bad c && exprNoVarPred bad y && exprNoVarPred bad n
  | .ofForm f => formNoVarPred bad f
  | .iterRec _ i c st bs =>
      exprNoVarPred bad i && formNoVarPred bad c && exprNoVarPred bad st && exprNoVarPred bad bs

def exprListNoVarPred {d : Nat} {V : Type} (bad : V → Bool) : List (Expr d V) → Bool
  | [] => true
  | e :: es => exprNoVarPred bad e && exprListNoVarPred bad es

def recFieldsNoVarPred {d : Nat} {V : Type} (bad : V → Bool) : List (Nat × Expr d V) → Bool
  | [] => true
  | (_, e) :: fs => exprNoVarPred bad e && recFieldsNoVarPred bad fs

def formNoVarPred {d : Nat} {V : Type} (bad : V → Bool) : Form d V → Bool
  | .truth _ => true
  | .ofExpr e | .isFiniteSet e | .isABag e => exprNoVarPred bad e
  | .eq a b | .bagIn a b | .sqSubseteq a b => exprNoVarPred bad a && exprNoVarPred bad b
  | .mem a s | .subsetEq a s => exprNoVarPred bad a && setPredNoVarPred bad s
  | .conj a b | .disj a b | .impl a b | .iff a b => formNoVarPred bad a && formNoVarPred bad b
  | .neg a => formNoVarPred bad a
  | .ite c y n => formNoVarPred bad c && formNoVarPred bad y && formNoVarPred bad n
  | .letBind v b => exprNoVarPred bad v && formNoVarPred bad b
  | .all dm b | .some dm b => setPredNoVarPred bad dm && formNoVarPred bad b
  | .atomRel _ args => exprListNoVarPred bad args

def setPredNoVarPred {d : Nat} {V : Type} (bad : V → Bool) : SetPred d V → Bool
  | .expr e => exprNoVarPred bad e
  | .atomPred _ | .group _ => true
  | .enum es => exprListNoVarPred bad es
  | .cup a b | .cap a b | .diff a b | .fnSet a b => setPredNoVarPred bad a && setPredNoVarPred bad b
  | .subset p | .seq p => setPredNoVarPred bad p
  | .times ps => setPredListNoVarPred bad ps
  | .recSet fs => recSetFieldsNoVarPred bad fs
  | .filter dm p => setPredNoVarPred bad dm && formNoVarPred bad p

def setPredListNoVarPred {d : Nat} {V : Type} (bad : V → Bool) : List (SetPred d V) → Bool
  | [] => true
  | p :: ps => setPredNoVarPred bad p && setPredListNoVarPred bad ps

def recSetFieldsNoVarPred {d : Nat} {V : Type} (bad : V → Bool) : List (Nat × SetPred d V) → Bool
  | [] => true
  | (_, p) :: fs => setPredNoVarPred bad p && recSetFieldsNoVarPred bad fs
end

def isLastVarExpr {d cLen : Nat} {V : Type} [BEq V] (lv : V) : Expr d (ExtVar V cLen) → Bool
  | .var (.inl v) => v == lv
  | _ => false

def isSortOrEmptySetPred {d cLen : Nat} {V : Type} (gAlloc : Fin d) (emptyKey : Nat) :
    SetPred d (ExtVar V cLen) → Bool
  | .cup (.group m) (.enum [.atom a]) => maskEqb m (singleMask gAlloc) && a == emptyKey
  | .cup (.enum [.atom a]) (.group m) => maskEqb m (singleMask gAlloc) && a == emptyKey
  | .expr (.cup (.groupSet m) (.setEnum [.atom a])) => maskEqb m (singleMask gAlloc) && a == emptyKey
  | .expr (.cup (.setEnum [.atom a]) (.groupSet m)) => maskEqb m (singleMask gAlloc) && a == emptyKey
  | _ => false

def formLastIndiff {d cLen : Nat} {V : Type} [BEq V]
    (lv : V) (gAlloc : Fin d) (emptyKey : Nat) : Form d (ExtVar V cLen) → Bool
  | .eq a (.atom k) =>
      if isLastVarExpr lv a && k == emptyKey then true
      else exprNoVarPred (fun ev => match ev with | .inl v => v == lv | .inr _ => false) a
  | .eq (.atom k) b =>
      if isLastVarExpr lv b && k == emptyKey then true
      else exprNoVarPred (fun ev => match ev with | .inl v => v == lv | .inr _ => false) b
  | .mem a s =>
      if isLastVarExpr lv a && isSortOrEmptySetPred gAlloc emptyKey s then true
      else
        let bad : ExtVar V cLen → Bool := fun ev => match ev with | .inl v => v == lv | .inr _ => false
        exprNoVarPred bad a && setPredNoVarPred bad s
  | .conj a b => formLastIndiff lv gAlloc emptyKey a && formLastIndiff lv gAlloc emptyKey b
  | .disj a b => formLastIndiff lv gAlloc emptyKey a && formLastIndiff lv gAlloc emptyKey b
  | .neg a => formLastIndiff lv gAlloc emptyKey a
  | .impl a b => formLastIndiff lv gAlloc emptyKey a && formLastIndiff lv gAlloc emptyKey b
  | .iff a b => formLastIndiff lv gAlloc emptyKey a && formLastIndiff lv gAlloc emptyKey b
  | .ite c y n =>
      formLastIndiff lv gAlloc emptyKey c &&
      formLastIndiff lv gAlloc emptyKey y &&
      formLastIndiff lv gAlloc emptyKey n
  | .letBind v b =>
      let bad : ExtVar V cLen → Bool := fun ev => match ev with | .inl v => v == lv | .inr _ => false
      exprNoVarPred bad v && formLastIndiff lv gAlloc emptyKey b
  | .all dm b | .some dm b =>
      let bad : ExtVar V cLen → Bool := fun ev => match ev with | .inl v => v == lv | .inr _ => false
      setPredNoVarPred bad dm && formLastIndiff lv gAlloc emptyKey b
  | other =>
      let bad : ExtVar V cLen → Bool := fun ev => match ev with | .inl v => v == lv | .inr _ => false
      formNoVarPred bad other

def exprElemsFreeOfSort {d : Nat} {V : Type} (g0 : Fin d) : Expr d V → Bool
  | .groupSet m => !(m g0)
  | .setEnum es => es.all (fun e => match e with | .atom _ => true | _ => false)
  | .cup a b => exprElemsFreeOfSort g0 a && exprElemsFreeOfSort g0 b
  | .atomSetOp _ _ => true
  | _ => false

def setPredFreeOfSort {d : Nat} {V : Type} (g0 : Fin d) : SetPred d V → Bool
  | .group m => !(m g0)
  | .atomPred _ => true
  | .enum es => es.all (fun e => match e with | .atom _ => true | _ => false)
  | .expr e => exprElemsFreeOfSort g0 e
  | .cup a b => setPredFreeOfSort g0 a && setPredFreeOfSort g0 b
  | .cap a _ => setPredFreeOfSort g0 a
  | .diff a _ => setPredFreeOfSort g0 a
  | .filter dm _ => setPredFreeOfSort g0 dm
  | _ => false

def isNonAtomExpr {d : Nat} {V : Type} : Expr d V → Bool
  | .seqLit _ | .setEnum _ | .recLit _ | .colonGt _ _ | .atAt _ _
  | .fnConstruct _ _ | .groupSet _ | .fnSet _ _ | .recSet _ | .powerset _
  | .cartesian _ => true
  | _ => false

def fieldsNodup {α : Type} : List (Nat × α) → Bool
  | [] => true
  | (fid, _) :: rest => rest.all (fun p => p.1 != fid) && fieldsNodup rest

def lookupRecField {d : Nat} {V : Type} (fid : Nat) : List (Nat × Expr d V) → Option (Expr d V)
  | [] => none
  | (k, e) :: rest => if k == fid then some e else lookupRecField fid rest

def peelRecProj {d : Nat} {V : Type} : Expr d V → Expr d V
  | .fnApp f arg =>
      let f' := peelRecProj f
      let arg' := peelRecProj arg
      match f', arg' with
      | .recLit fs, .atom fid =>
          if fieldsNodup fs then
            match lookupRecField fid fs with
            | some sub => sub
            | none => .fnApp f' arg'
          else .fnApp f' arg'
      | _, _ => .fnApp f' arg'
  | e => e

def exprEqbRecProj {d : Nat} {V : Type} [BEq V] (a b : Expr d V) : Bool :=
  exprEqb a b || exprEqb (peelRecProj a) (peelRecProj b)

def isAppChainOf {d : Nat} {V : Type} [BEq V] (target : Expr d V) : Expr d V → Bool
  | .fnApp f _ => exprEqbRecProj f target || isAppChainOf target f
  | _ => false

def formContainsNeqAtom {d : Nat} {V : Type} [BEq V] (target : Expr d V) (atomId : Nat) : Form d V → Bool
  | .conj a b => formContainsNeqAtom target atomId a || formContainsNeqAtom target atomId b
  | .neg (.eq a b) =>
      (match b with | .atom k => k == atomId && exprEqbRecProj a target | _ => false) ||
      (match a with | .atom k => k == atomId && exprEqbRecProj b target | _ => false)
  | .eq a b =>
      (match b with | .atom _ => isAppChainOf target a | _ => false) ||
      (match a with | .atom _ => isAppChainOf target b | _ => false)
  | .mem a (.enum es) => isAppChainOf target a && es.all (fun e => match e with | .atom _ => true | _ => false)
  | .mem a (.expr (.setEnum es)) => isAppChainOf target a && es.all (fun e => match e with | .atom _ => true | _ => false)
  | .letBind _ _ => false
  | _ => false

def exprNeqAtom {d : Nat} {V : Type} [BEq V] (atomId : Nat) (guard : Form d V) : Expr d V → Bool
  | .atom k => k != atomId
  | .ite _ y n => exprNeqAtom atomId guard y && exprNeqAtom atomId guard n
  | e => isNonAtomExpr e || formContainsNeqAtom e atomId guard

def applyPathExpr {d : Nat} {V : Type} (e : Expr d V) : List Nat → Expr d V
  | [] => e
  | fid :: rest => applyPathExpr (.fnApp e (.atom fid)) rest

def exprExtractsTo {d : Nat} {V : Type} [BEq V] (e : Expr d V) (path : List Nat) (target : Expr d V) : Bool :=
  match path with
  | [] => exprEqb e target
  | fid :: rest =>
      if exprEqb (applyPathExpr e path) target then true
      else match e with
        | .recLit fs =>
            if fieldsNodup fs then
              match lookupRecField fid fs with
              | some sub => exprExtractsTo sub rest target
              | none => false
            else false
        | _ => false

def formProvesEq {d : Nat} {V : Type} [BEq V] (lhs rhs : Expr d V) : Form d V → Bool
  | .conj a b => formProvesEq lhs rhs a || formProvesEq lhs rhs b
  | .eq a b => (exprEqb a lhs && exprEqb b rhs) || (exprEqb a rhs && exprEqb b lhs)
  | _ => false

/-! ### Section 4: `FreshAllocSymRule` Model & Decidable Checker -/

structure MapDefaultSpec (d : Nat) (V : Type) where
  var : V
  outerSort : Option (Fin d)
  defaultAtom : Nat

structure ElemFixedSpec (d : Nat) (V : Type) where
  var : V
  outerSort : Option (Fin d)

inductive WitnessSource (d : Nat) (V : Type) where
  | mapSource (var : V) (outerSort : Option (Fin d)) (valPath : List Nat) (emptyAtom : Nat)
  | setSource (var : V) (outerSort : Option (Fin d)) (keyPath : List Nat) (valPath : List Nat)

inductive StepBound (d cLen : Nat) (V : Type) where
  | freeDom (dom : SetPred d (ExtVar V cLen))
  | allocSortKey
  | memSetVar (v : V)
  | memMapSetVar (v : V) (idx : Expr d (ExtVar V cLen))

structure InitBranch (d cLen : Nat) (V : Type) where
  bounds : List (SetPred d (ExtVar V cLen))
  guard : Form d (ExtVar V cLen)
  inits : V → Expr d (ExtVar V cLen)

structure StepBranch (d cLen : Nat) (V : Type) where
  bounds : List (StepBound d cLen V)
  preGuard : Form d (ExtVar V cLen)
  allocVal : Option (Expr d (ExtVar V cLen))
  postGuard : Form d (ExtVar V cLen)
  updates : V → Expr d (ExtVar V cLen)

structure Spec (d : Nat) (sizes : Fin d → Nat) (V : Type) (consts : List (ConstVal sizes)) where
  gAlloc : Fin d
  tblVar : V
  emptyAtom : Nat
  lastVar : Option (V × Nat) := none
  retained : V → Bool
  mapDefaults : List (MapDefaultSpec d V) := []
  elemFixedVars : List (ElemFixedSpec d V) := []
  witnessSources : List (WitnessSource d V) := []
  initBranches : List (InitBranch d consts.length V)
  stepBranches : List (StepBranch d consts.length V)
  obsForm : Form d (ExtVar V consts.length)
  initObsForm : Form d (ExtVar V consts.length) := .truth true
  constraintForm : Form d (ExtVar V consts.length) := .truth true
  actionConstraintForm : Form d (ExtVar V consts.length) := .truth true
  actionObsForm : Form d (ExtVar V consts.length) := .truth true

def isSingleGroupBound {d cLen : Nat} {V : Type} (g : Fin d) : StepBound d cLen V → Bool
  | .freeDom (.group m) => maskEqb m (singleMask g)
  | .freeDom (.expr (.groupSet m)) => maskEqb m (singleMask g)
  | _ => false

def isBoundOfSort {d cLen : Nat} {V : Type} (bounds : List (StepBound d cLen V))
    (g : Fin d) (dbIdx : Nat) : Bool :=
  if h : dbIdx < bounds.length then
    isSingleGroupBound g bounds[bounds.length - 1 - dbIdx]
  else false

def guardProvesAllocated {d cLen : Nat} {V : Type} [BEq V]
    (tblVar : V) (emptyAtom : Nat) (mapDefaults : List (MapDefaultSpec d V))
    (bounds : List (StepBound d cLen V)) (preGuard : Form d (ExtVar V cLen)) (dbIdx : Nat) : Bool :=
  formContainsNeqAtom (.fnApp (.var (.inl tblVar)) (.localVar dbIdx)) emptyAtom preGuard ||
  mapDefaults.any (fun md =>
    match md.outerSort with
    | none =>
        formContainsNeqAtom (.fnApp (.var (.inl md.var)) (.localVar dbIdx)) md.defaultAtom preGuard
    | some gOuter =>
        (List.range bounds.length).any (fun idxDb =>
          isBoundOfSort bounds gOuter idxDb &&
          formContainsNeqAtom
            (.fnApp (.fnApp (.var (.inl md.var)) (.localVar idxDb)) (.localVar dbIdx))
            md.defaultAtom preGuard))

def isTblInitExpr {d cLen : Nat} {V : Type} [BEq V]
    (gAlloc : Fin d) (atomId : Nat) (e : Expr d (ExtVar V cLen)) : Bool :=
  exprEqb e (.fnConstruct (.groupSet (singleMask gAlloc)) (.atom atomId))

def isMapDefaultInitExpr {d cLen : Nat} {V : Type} [BEq V]
    (gAlloc : Fin d) (md : MapDefaultSpec d V) (e : Expr d (ExtVar V cLen)) : Bool :=
  match md.outerSort with
  | none => exprEqb e (.fnConstruct (.groupSet (singleMask gAlloc)) (.atom md.defaultAtom))
  | some gOuter =>
      exprEqb e (.fnConstruct (.groupSet (singleMask gOuter))
        (.fnConstruct (.groupSet (singleMask gAlloc)) (.atom md.defaultAtom)))

def isElemFixedInitExpr {d cLen : Nat} {V : Type} [BEq V]
    (ef : ElemFixedSpec d V) (e : Expr d (ExtVar V cLen)) : Bool :=
  match ef.outerSort with
  | none => exprEqb e (.setEnum [])
  | some gOuter => exprEqb e (.fnConstruct (.groupSet (singleMask gOuter)) (.setEnum []))

/-- Classify how a step branch updates a `MapDefaultSpec` variable `mv`. -/
inductive MapUpdKind (d cLen : Nat) (V : Type) where
  | unchanged
  | single0 (valExpr : Expr d (ExtVar V cLen))
  | broadcast1 (gOuter : Fin d) (valExpr : Expr d (ExtVar V cLen))
  | single1 (idxDb : Nat) (valExpr : Expr d (ExtVar V cLen))

def classifyMapUpd {d cLen : Nat} {V : Type} [BEq V]
    (mv : V) (outerSort : Option (Fin d)) (hasAlloc : Bool)
    (bounds : List (StepBound d cLen V)) (upd : Expr d (ExtVar V cLen)) :
    Option (MapUpdKind d cLen V) :=
  if exprEqb upd (.var (.inl mv)) then some .unchanged
  else if !hasAlloc then none
  else match outerSort with
    | none =>
        match upd with
        | .except (.var (.inl v)) (.localVar 0) valExpr =>
            if v == mv then some (.single0 valExpr) else none
        | _ => none
    | some gOuter =>
        match upd with
        | .fnConstruct (.groupSet m) (.except (.fnApp (.var (.inl v)) (.localVar 0)) (.localVar 1) valExpr) =>
            if maskEqb m (singleMask gOuter) && v == mv then some (.broadcast1 gOuter valExpr) else none
        | .except (.var (.inl v1)) (.localVar idxDb)
            (.except (.localVar 0) (.localVar 1) valExpr) =>
            if v1 == mv && idxDb > 0 && isBoundOfSort bounds gOuter (idxDb - 1) then
              some (.single1 (idxDb - 1) valExpr)
            else none
        | _ => none

/-- Classify how a step branch updates an `ElemFixedSpec` variable `ev`. -/
inductive SetUpdKind (d cLen : Nat) (V : Type) where
  | unchanged
  | add0 (elem : Expr d (ExtVar V cLen))
  | rem0 (elem : Expr d (ExtVar V cLen))
  | broadcastAdd1 (gOuter : Fin d) (elem : Expr d (ExtVar V cLen))
  | singleAdd1 (idxDb : Nat) (elem : Expr d (ExtVar V cLen))
  | singleRem1 (idxDb : Nat) (elem : Expr d (ExtVar V cLen))

def classifySetUpd {d cLen : Nat} {V : Type} [BEq V]
    (ev : V) (outerSort : Option (Fin d)) (hasAlloc : Bool)
    (bounds : List (StepBound d cLen V)) (upd : Expr d (ExtVar V cLen)) :
    Option (SetUpdKind d cLen V) :=
  if exprEqb upd (.var (.inl ev)) then some .unchanged
  else
    let idxShift := if hasAlloc then 1 else 0
    match outerSort with
    | none =>
        match upd with
        | .cup (.var (.inl v)) (.setEnum [elem]) => if v == ev then some (.add0 elem) else none
        | .setMinus (.var (.inl v)) (.setEnum [elem]) => if v == ev then some (.rem0 elem) else none
        | _ => none
    | some gOuter =>
        match upd with
        | .fnConstruct (.groupSet m) (.cup (.fnApp (.var (.inl v)) (.localVar 0)) (.setEnum [elem])) =>
            if maskEqb m (singleMask gOuter) && v == ev then some (.broadcastAdd1 gOuter elem) else none
        | .except (.var (.inl v1)) (.localVar idxDb)
            (.cup (.localVar 0) (.setEnum [elem])) =>
            if v1 == ev && idxDb >= idxShift &&
               isBoundOfSort bounds gOuter (idxDb - idxShift) then
              some (.singleAdd1 (idxDb - idxShift) elem)
            else none
        | .except (.var (.inl v1)) (.localVar idxDb)
            (.setMinus (.localVar 0) (.setEnum [elem])) =>
            if v1 == ev && idxDb >= idxShift &&
               isBoundOfSort bounds gOuter (idxDb - idxShift) then
              some (.singleRem1 (idxDb - idxShift) elem)
            else none
        | _ => none

def checkMapWitnessStep {d cLen : Nat} {V : Type} [BEq V]
    (sizes : Fin d → Nat) (b : StepBranch d cLen V)
    (mv : V) (outerSort : Option (Fin d)) (valPath : List Nat) (sentAtom : Nat) : Bool × Bool :=
  match b.allocVal with
  | none =>
      (exprEqb (b.updates mv) (.var (.inl mv)), false)
  | some vExpr =>
      match classifyMapUpd mv outerSort true b.bounds (b.updates mv) with
      | some .unchanged => (true, false)
      | some (.single0 valExpr) =>
          let ok := exprExtractsTo valExpr valPath (shiftExpr 2 vExpr) &&
                    exprNeqAtom sentAtom (.conj (shiftForm 2 b.preGuard) (shiftForm 1 b.postGuard)) valExpr
          (ok, ok)
      | some (.broadcast1 gOuter valExpr) =>
          let ok := exprExtractsTo valExpr valPath (shiftExpr 3 vExpr) &&
                    exprNeqAtom sentAtom (.conj (shiftForm 3 b.preGuard) (shiftForm 2 b.postGuard)) valExpr
          (ok, ok && (sizes gOuter > 0))
      | some (.single1 _ valExpr) =>
          let ok := exprExtractsTo valExpr valPath (shiftExpr 3 vExpr) &&
                    exprNeqAtom sentAtom (.conj (shiftForm 3 b.preGuard) (shiftForm 2 b.postGuard)) valExpr
          (ok, ok)
      | none => (false, false)

def checkSetWitnessStep {d cLen : Nat} {V : Type} [BEq V]
    (sizes : Fin d → Nat) (b : StepBranch d cLen V)
    (sv : V) (outerSort : Option (Fin d)) (keyPath valPath : List Nat)
    (hasMapWitnessForH : Bool) : Bool × Bool :=
  match b.allocVal with
  | none =>
      (exprEqb (b.updates sv) (.var (.inl sv)), false)
  | some vExpr =>
      match classifySetUpd sv outerSort true b.bounds (b.updates sv) with
      | some .unchanged => (true, false)
      | some (.add0 elem) =>
          let ok := exprExtractsTo elem keyPath (.localVar 0) &&
                    exprExtractsTo elem valPath (shiftExpr 1 vExpr)
          (ok, ok)
      | some (.rem0 elem) =>
          let ok := hasMapWitnessForH && formProvesEq (applyPathExpr elem keyPath) (.localVar 0) b.postGuard
          (ok, false)
      | some (.broadcastAdd1 gOuter elem) =>
          let ok := exprExtractsTo elem keyPath (.localVar 1) &&
                    exprExtractsTo elem valPath (shiftExpr 2 vExpr)
          (ok, ok && (sizes gOuter > 0))
      | some (.singleAdd1 _ elem) =>
          let ok := exprExtractsTo elem keyPath (.localVar 1) &&
                    exprExtractsTo elem valPath (shiftExpr 2 vExpr)
          (ok, ok)
      | some (.singleRem1 _ elem) =>
          let ok := hasMapWitnessForH && formProvesEq (applyPathExpr elem keyPath) (.localVar 1) (shiftForm 1 b.postGuard)
          (ok, false)
      | none => (false, false)

def checkStepBounds {d cLen : Nat} {V : Type} [BEq V]
    (gAlloc : Fin d) (tblVar : V) (emptyAtom : Nat)
    (mapDefaults : List (MapDefaultSpec d V)) (elemFixedVars : List (ElemFixedSpec d V))
    (b : StepBranch d cLen V) : Bool :=
  let n := b.bounds.length
  (List.range n).all fun i =>
    let dbIdx := n - 1 - i
    if h : i < b.bounds.length then
      match b.bounds[i] with
      | .freeDom dom => setPredFreeOfSort gAlloc dom
      | .allocSortKey => guardProvesAllocated tblVar emptyAtom mapDefaults b.bounds b.preGuard dbIdx
      | .memSetVar v => elemFixedVars.any (fun ef => ef.var == v && ef.outerSort.isNone)
      | .memMapSetVar v idx =>
          match idx with
          | .localVar idxDb =>
              elemFixedVars.any (fun ef =>
                ef.var == v &&
                match ef.outerSort with
                | some gO =>
                    if hlt : idxDb < i then
                      isSingleGroupBound gO (b.bounds[i - 1 - idxDb]'(by omega))
                    else false
                | none => false)
          | _ => false
    else false

def checkModel {d : Nat} {sizes : Fin d → Nat} {V : Type} [BEq V]
    {consts : List (ConstVal sizes)} (allVars : List V)
    (sp : Spec d sizes V consts) : Bool :=
  let noStateVar : ExtVar V consts.length → Bool := fun ev => match ev with | .inl _ => true | .inr _ => false
  let omitTbl := !sp.retained sp.tblVar
  let omitLast := match sp.lastVar with | some (lv, _) => !sp.retained lv | none => false
  -- 1. Constants free of gAlloc, non-empty allocator sort, distinct outer sorts
  constsFreeOfSort sp.gAlloc consts &&
  (sizes sp.gAlloc > 0) &&
  sp.mapDefaults.all (fun md => match md.outerSort with | none => true | some gO => gO != sp.gAlloc) &&
  sp.elemFixedVars.all (fun ef => match ef.outerSort with | none => true | some gO => gO != sp.gAlloc) &&
  -- 2. Only tblVar and optional lastVar may be omitted from VIEW; every
  -- state variable belongs to one tracked allocator/witness/window category.
  allVars.all (fun v =>
    (sp.retained v || v == sp.tblVar ||
      match sp.lastVar with | some (lv, _) => v == lv | none => false) &&
    (v == sp.tblVar ||
      (match sp.lastVar with | some (lv, _) => v == lv | none => false) ||
      sp.mapDefaults.any (fun md => md.var == v) ||
      sp.elemFixedVars.any (fun ef => ef.var == v))) &&
  -- 3. Witness sources (when tblVar is omitted) refer only to retained tracked vars with non-empty outer sorts
  (!omitTbl || sp.witnessSources.all (fun ws =>
    match ws with
    | .mapSource v outer _ sent =>
        sp.retained v &&
        (match outer with | none => true | some gO => sizes gO > 0) &&
        sp.mapDefaults.any (fun md => md.var == v && md.outerSort == outer && md.defaultAtom == sent)
    | .setSource v outer _ _ =>
        sp.retained v &&
        (match outer with | none => true | some gO => sizes gO > 0) &&
        sp.elemFixedVars.any (fun ef => ef.var == v && ef.outerSort == outer))) &&
  -- 4. Init branches
  sp.initBranches.all (fun ib =>
    ib.bounds.all (fun dom => setPredFreeOfSort sp.gAlloc dom && setPredNoVarPred noStateVar dom) &&
    formNoVarPred noStateVar ib.guard &&
    allVars.all (fun v => exprNoVarPred noStateVar (ib.inits v)) &&
    isTblInitExpr sp.gAlloc sp.emptyAtom (ib.inits sp.tblVar) &&
    (match sp.lastVar with
     | none => true
     | some (lv, emptyKey) => exprEqb (ib.inits lv) (.atom emptyKey)) &&
    sp.mapDefaults.all (fun md => isMapDefaultInitExpr sp.gAlloc md (ib.inits md.var)) &&
    sp.elemFixedVars.all (fun ef => isElemFixedInitExpr ef (ib.inits ef.var))) &&
  -- 5. Step branches
  sp.stepBranches.all (fun b =>
    checkStepBounds sp.gAlloc sp.tblVar sp.emptyAtom sp.mapDefaults sp.elemFixedVars b &&
    -- tblVar update
    (match b.allocVal with
     | none => exprEqb (b.updates sp.tblVar) (.var (.inl sp.tblVar))
     | some vExpr =>
         exprNeqAtom sp.emptyAtom b.preGuard vExpr &&
         exprEqb (b.updates sp.tblVar) (.except (.var (.inl sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr))) &&
    -- lastVar update
    (match sp.lastVar with
     | none => true
     | some (lv, _) =>
         match b.allocVal with
         | none => exprEqb (b.updates lv) (.var (.inl lv))
         | some _ => exprEqb (b.updates lv) (.localVar 0)) &&
    -- mapDefaults updates
    sp.mapDefaults.all (fun md => (classifyMapUpd md.var md.outerSort b.allocVal.isSome b.bounds (b.updates md.var)).isSome) &&
    -- elemFixedVars updates
    sp.elemFixedVars.all (fun ef => (classifySetUpd ef.var ef.outerSort b.allocVal.isSome b.bounds (b.updates ef.var)).isSome) &&
    -- optional VIEW witness preservation
    (!omitTbl ||
      let mapChecks := sp.witnessSources.map (fun ws =>
        match ws with
        | .mapSource v outer vp sent => checkMapWitnessStep sizes b v outer vp sent
        | .setSource _ _ _ _ => (true, false))
      let mapAllOk := mapChecks.all Prod.fst
      let hasMapWitnessH := mapChecks.any Prod.snd
      let setChecks := sp.witnessSources.map (fun ws =>
        match ws with
        | .setSource v outer kp vp => checkSetWitnessStep sizes b v outer kp vp hasMapWitnessH
        | .mapSource _ _ _ _ => (true, false))
      let setAllOk := setChecks.all Prod.fst
      let hasAnyWitnessH := hasMapWitnessH || setChecks.any Prod.snd
      mapAllOk && setAllOk && (!b.allocVal.isSome || hasAnyWitnessH)) &&
    -- optional lastVar indifference in step
    (!omitLast || match sp.lastVar with
      | none => true
      | some (lv, emptyKey) =>
          let bad : ExtVar V consts.length → Bool := fun ev => match ev with | .inl v => v == lv | .inr _ => false
          b.bounds.all (fun sb => match sb with
            | .freeDom dom => setPredNoVarPred bad dom
            | .allocSortKey => true
            | .memSetVar v => v != lv
            | .memMapSetVar v idx => v != lv && exprNoVarPred bad idx) &&
          formLastIndiff lv sp.gAlloc emptyKey b.preGuard &&
          formLastIndiff lv sp.gAlloc emptyKey b.postGuard &&
          (match b.allocVal with | none => true | some ve => exprNoVarPred bad ve) &&
          allVars.all (fun v => v == lv || exprNoVarPred bad (b.updates v)))) &&
  -- 6. Optional lastVar indifference in observations & constraints
  (!omitLast || match sp.lastVar with
    | none => true
    | some (lv, emptyKey) =>
        formLastIndiff lv sp.gAlloc emptyKey sp.obsForm &&
        formLastIndiff lv sp.gAlloc emptyKey sp.initObsForm &&
        formLastIndiff lv sp.gAlloc emptyKey sp.constraintForm &&
        formLastIndiff lv sp.gAlloc emptyKey sp.actionConstraintForm &&
        formLastIndiff lv sp.gAlloc emptyKey sp.actionObsForm)

/-! ### Section 5: Semantics, `allocKey`, & `Val` / `Expr` Lemmas -/

noncomputable section

structure Semantics (d : Nat) (sizes : Fin d → Nat) (A : Type) [HasNatAtom A] where
  ops : AtomOps A
  atomVal_inj : ∀ i j, ops.atomVal i = ops.atomVal j → i = j
  valRank : RawVal (Key sizes) A → Nat

def pushList {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (env : Env sizes A) : List (Val sizes A) → Env sizes A
  | [] => env
  | w :: ws => pushList (push env w) ws

theorem renameEnv_pushList {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) :
    ∀ (env : Env sizes A) (ws : List (Val sizes A)),
      renameEnv p (pushList env ws) = pushList (renameEnv p env) (ws.map (renameVal p))
  | _, [] => rfl
  | env, w :: ws => by
    simp only [pushList, List.map_cons, ← renameEnv_push]
    exact renameEnv_pushList p (push env w) ws

theorem pushList_add {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] :
    ∀ (env : Env sizes A) (ws : List (Val sizes A)) (n : Nat),
      pushList env ws (ws.length + n) = env n
  | _, [], _ => by simp [pushList]
  | env, w :: ws, n => by
    simp only [pushList, List.length_cons]
    have heq : ws.length + 1 + n = ws.length + (n + 1) := by omega
    rw [heq, pushList_add (push env w) ws (n + 1)]
    rfl

theorem pushList_lookup_rev {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] :
    ∀ (env : Env sizes A) (ws : List (Val sizes A)) (i : Nat) (hi : i < ws.length),
      pushList env ws (ws.length - 1 - i) = ws[i]
  | _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | env, w :: ws, i, hi => by
    simp only [pushList, List.length_cons]
    cases i with
    | zero =>
      have heq : ws.length + 1 - 1 - 0 = ws.length + 0 := by omega
      rw [heq, pushList_add (push env w) ws 0]
      rfl
    | succ j =>
      have hj : j < ws.length := Nat.lt_of_succ_lt_succ hi
      have heq : ws.length + 1 - 1 - (j + 1) = ws.length - 1 - j := by omega
      rw [heq]
      exact pushList_lookup_rev (push env w) ws j hj

/-! ### Section 6: `Val` Function/Update Helpers & Order-Dependent `allocKey` -/

theorem Val.key_ne_atom {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (k : Key sizes) (a : A) : Val.key k ≠ Val.atom a :=
  fun h => @Quotient.exact _ (valSetoid (Key sizes) A) (.key k) (.atom a) h

theorem Val.fn_ne_atom {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ps : List (Val sizes A × Val sizes A)) (a : A) : Val.fn ps ≠ Val.atom a :=
  fun h => @Quotient.exact _ (valSetoid (Key sizes) A) (.fn _) (.atom a) h

theorem Val.set_ne_atom {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (xs : List (Val sizes A)) (a : A) : Val.set xs ≠ Val.atom a :=
  fun h => @Quotient.exact _ (valSetoid (Key sizes) A) (.set _) (.atom a) h

theorem Val.seq_ne_atom {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (xs : List (Val sizes A)) (a : A) : Val.seq xs ≠ Val.atom a :=
  fun h => @Quotient.exact _ (valSetoid (Key sizes) A) (.seq _) (.atom a) h

theorem Val.apply_atom_eq_err {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (a : A) (k : Val sizes A) : Val.apply (Val.atom a) k = Val.err := by
  unfold Val.apply Val.fnLookup
  have hno : ¬ ∃ v, Val.mapsTo (Val.atom a) k v ∧ ∀ w, Val.mapsTo (Val.atom a) k w → w = v := by
    rintro ⟨v, hm, _⟩
    exact hm
  simp [hno]

theorem Val.apply_err_eq_err {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (k : Val sizes A) : Val.apply (Val.err (sizes := sizes) (A := A)) k = Val.err := by
  unfold Val.apply Val.fnLookup
  have hno : ¬ ∃ v, Val.mapsTo Val.err k v ∧ ∀ w, Val.mapsTo Val.err k w → w = v := by
    rintro ⟨v, hm, _⟩
    exact hm
  simp [hno]

theorem Val.mem_domain_iff {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {f : Val sizes A} (hfn : Val.isFn f) (k : Val sizes A) :
    Val.mem k (Val.domain f) ↔ ∃ v, Val.mapsTo f k v := by
  induction f using Quotient.ind with
  | _ fr =>
    have hps : ∃ ps, rawFnPairs fr = some ps := by
      cases fr with
      | fn ps => exact ⟨ps, rfl⟩
      | seq xs => exact ⟨seqPairs xs, rfl⟩
      | _ => cases hfn
    rcases hps with ⟨ps, hps⟩
    have hdom : Val.domain (Quotient.mk _ fr) = Val.set (ps.map fun kv => mkVal kv.1) := by
      change (match rawFnPairs fr with | some ps => Val.set (ps.map fun (kv : _ × _) => mkVal kv.1) | none => Val.err) = _
      rw [hps]
    have hmt : ∀ v, Val.mapsTo (Quotient.mk _ fr) k v ↔ ∃ kv ∈ ps, mkVal kv.1 = k ∧ mkVal kv.2 = v := fun v => by
      change (match rawFnPairs fr with | some ps => ∃ kv ∈ ps, mkVal kv.1 = k ∧ mkVal kv.2 = v | none => False) ↔ _
      rw [hps]
    rw [hdom, Val.mem_set_iff]
    constructor
    · intro hm
      rcases List.mem_map.mp hm with ⟨kv, hkv, h1⟩
      exact ⟨mkVal kv.2, (hmt _).mpr ⟨kv, hkv, h1, rfl⟩⟩
    · rintro ⟨v, hv⟩
      rcases (hmt v).mp hv with ⟨kv, hkv, h1, _⟩
      exact List.mem_map.mpr ⟨kv, hkv, h1⟩

theorem Val.apply_of_mapsTo {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {f k v : Val sizes A} (hsv : Val.isSingleValuedFn f) (hm : Val.mapsTo f k v) :
    Val.apply f k = v := by
  unfold Val.apply
  rw [Val.fnLookup_unique hm (fun w hw => hsv.2 k w v hw hm)]
  rfl

theorem Val.mapsTo_of_mem_domain {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {f k : Val sizes A} (hsv : Val.isSingleValuedFn f) (hm : Val.mem k (Val.domain f)) :
    Val.mapsTo f k (Val.apply f k) := by
  rcases (Val.mem_domain_iff hsv.1 k).mp hm with ⟨v, hv⟩
  rwa [Val.apply_of_mapsTo hsv hv]

theorem Val.fn_ext_total {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {f1 f2 : Val sizes A} (h1 : Val.isSingleValuedFn f1) (h2 : Val.isSingleValuedFn f2)
    (hdom : Val.domain f1 = Val.domain f2)
    (happ : ∀ k, Val.mem k (Val.domain f1) → Val.apply f1 k = Val.apply f2 k) :
    f1 = f2 := by
  induction f1 using Quotient.ind with
  | _ r1 =>
    induction f2 using Quotient.ind with
    | _ r2 =>
      have hp1 : ∃ ps, rawFnPairs r1 = some ps := by
        cases r1 with | fn ps => exact ⟨ps, rfl⟩ | seq xs => exact ⟨seqPairs xs, rfl⟩ | _ => cases h1.1
      have hp2 : ∃ qs, rawFnPairs r2 = some qs := by
        cases r2 with | fn qs => exact ⟨qs, rfl⟩ | seq ys => exact ⟨seqPairs ys, rfl⟩ | _ => cases h2.1
      rcases hp1 with ⟨ps, hps⟩
      rcases hp2 with ⟨qs, hqs⟩
      apply Quotient.sound
      change ValEq r1 r2
      rw [ValEq.fnPairs_iff hps hqs]
      have hmt1 : ∀ a b, Val.mapsTo (Quotient.mk _ r1) a b ↔ ∃ kv ∈ ps, mkVal kv.1 = a ∧ mkVal kv.2 = b := fun a b => by
        change (match rawFnPairs r1 with | some ps => ∃ kv ∈ ps, mkVal kv.1 = a ∧ mkVal kv.2 = b | none => False) ↔ _
        rw [hps]
      have hmt2 : ∀ a b, Val.mapsTo (Quotient.mk _ r2) a b ↔ ∃ kv ∈ qs, mkVal kv.1 = a ∧ mkVal kv.2 = b := fun a b => by
        change (match rawFnPairs r2 with | some qs => ∃ kv ∈ qs, mkVal kv.1 = a ∧ mkVal kv.2 = b | none => False) ↔ _
        rw [hqs]
      constructor
      · intro kv hkv
        have hm1 : Val.mapsTo (Quotient.mk _ r1) (mkVal kv.1) (mkVal kv.2) := (hmt1 _ _).mpr ⟨kv, hkv, rfl, rfl⟩
        have hd1 : Val.mem (mkVal kv.1) (Val.domain (Quotient.mk _ r1)) := (Val.mem_domain_iff h1.1 _).mpr ⟨_, hm1⟩
        have hd2 : Val.mem (mkVal kv.1) (Val.domain (Quotient.mk _ r2)) := hdom ▸ hd1
        have hm2 : Val.mapsTo (Quotient.mk _ r2) (mkVal kv.1) (Val.apply (Quotient.mk _ r2) (mkVal kv.1)) :=
          Val.mapsTo_of_mem_domain h2 hd2
        rw [← happ _ hd1, Val.apply_of_mapsTo h1 hm1] at hm2
        rcases (hmt2 _ _).mp hm2 with ⟨q, hq, hq1, hq2⟩
        exact ⟨q, hq, Quotient.exact hq1.symm, Quotient.exact hq2.symm⟩
      · intro q hq
        have hm2 : Val.mapsTo (Quotient.mk _ r2) (mkVal q.1) (mkVal q.2) := (hmt2 _ _).mpr ⟨q, hq, rfl, rfl⟩
        have hd2 : Val.mem (mkVal q.1) (Val.domain (Quotient.mk _ r2)) := (Val.mem_domain_iff h2.1 _).mpr ⟨_, hm2⟩
        have hd1 : Val.mem (mkVal q.1) (Val.domain (Quotient.mk _ r1)) := hdom.symm ▸ hd2
        have hm1 : Val.mapsTo (Quotient.mk _ r1) (mkVal q.1) (Val.apply (Quotient.mk _ r1) (mkVal q.1)) :=
          Val.mapsTo_of_mem_domain h1 hd1
        rw [happ _ hd1, Val.apply_of_mapsTo h2 hm2] at hm1
        rcases (hmt1 _ _).mp hm1 with ⟨kv, hkv, hkv1, hkv2⟩
        exact ⟨kv, hkv, Quotient.exact hkv1, Quotient.exact hkv2⟩

theorem Val.isSingleValuedFn_update {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {f : Val sizes A} (hsv : Val.isSingleValuedFn f) (k newV : Val sizes A) :
    Val.isSingleValuedFn (Val.update f k newV) := by
  refine ⟨Val.isFn_update hsv.1 k newV, fun k' w1 w2 h1 h2 => ?_⟩
  rw [Val.mapsTo_update_iff hsv.1] at h1 h2
  rcases h1 with ⟨rfl, rfl, _⟩ | ⟨hne1, hm1⟩
  · rcases h2 with ⟨_, rfl, _⟩ | ⟨hne2, _⟩
    · rfl
    · exact absurd rfl hne2
  · rcases h2 with ⟨heq, _, _⟩ | ⟨_, hm2⟩
    · exact absurd heq hne1
    · exact hsv.2 k' w1 w2 hm1 hm2

theorem Val.domain_update {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {f : Val sizes A} (hfn : Val.isFn f) (k newV : Val sizes A) :
    Val.domain (Val.update f k newV) = Val.domain f := by
  classical
  induction f using Quotient.ind with
  | _ fr =>
    have hps : ∃ ps, rawFnPairs fr = some ps := by
      cases fr with | fn ps => exact ⟨ps, rfl⟩ | seq xs => exact ⟨seqPairs xs, rfl⟩ | _ => cases hfn
    rcases hps with ⟨ps, hps⟩
    have hup : Val.update (Quotient.mk _ fr) k newV =
        Val.fn (ps.map fun kv => (mkVal kv.1, if mkVal kv.1 = k then newV else mkVal kv.2)) := by
      change (match rawFnPairs fr with
        | some ps => Val.fn (ps.map fun (kv : _ × _) => (mkVal kv.1, if mkVal kv.1 = k then newV else mkVal kv.2))
        | none => Val.err) = _
      rw [hps]
    have hdom1 : Val.domain (Val.update (Quotient.mk _ fr) k newV) =
        Val.set ((ps.map fun kv => (mkVal kv.1, if mkVal kv.1 = k then newV else mkVal kv.2)).map fun kv => mkVal (valOut kv.1)) := by
      rw [hup]
      change Val.set (((ps.map fun kv => (mkVal kv.1, if mkVal kv.1 = k then newV else mkVal kv.2)).map
        fun kv => (valOut kv.1, valOut kv.2)).map fun kv => mkVal kv.1) = _
      rw [List.map_map]; rfl
    have hdom2 : Val.domain (Quotient.mk _ fr) = Val.set (ps.map fun kv => mkVal kv.1) := by
      change (match rawFnPairs fr with | some ps => Val.set (ps.map fun (kv : _ × _) => mkVal kv.1) | none => Val.err) = _
      rw [hps]
    rw [hdom1, hdom2, Val.set_eq_iff]
    intro x
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨kv, hkv, rfl⟩, rfl⟩
      exact ⟨kv, hkv, (valOut_eq _).symm⟩
    · rintro ⟨kv, hkv, rfl⟩
      exact ⟨(mkVal kv.1, if mkVal kv.1 = k then newV else mkVal kv.2), ⟨kv, hkv, rfl⟩, valOut_eq _⟩

theorem Val.apply_update_eq {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {f : Val sizes A} (hsv : Val.isSingleValuedFn f) {k : Val sizes A}
    (hmem : Val.mem k (Val.domain f)) (newV : Val sizes A) :
    Val.apply (Val.update f k newV) k = newV := by
  have hold : ∃ old, Val.mapsTo f k old := (Val.mem_domain_iff hsv.1 k).mp hmem
  have hm : Val.mapsTo (Val.update f k newV) k newV :=
    (Val.mapsTo_update_iff hsv.1 k newV k newV).mpr (Or.inl ⟨rfl, rfl, hold⟩)
  exact Val.apply_of_mapsTo (Val.isSingleValuedFn_update hsv k newV) hm

theorem Val.apply_update_ne {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {f : Val sizes A} (hsv : Val.isSingleValuedFn f) {k k' : Val sizes A}
    (hne : k' ≠ k) (newV : Val sizes A) :
    Val.apply (Val.update f k newV) k' = Val.apply f k' := by
  by_cases hmem : Val.mem k' (Val.domain f)
  · have hm0 := Val.mapsTo_of_mem_domain hsv hmem
    have hm1 : Val.mapsTo (Val.update f k newV) k' (Val.apply f k') :=
      (Val.mapsTo_update_iff hsv.1 k newV k' (Val.apply f k')).mpr (Or.inr ⟨hne, hm0⟩)
    exact Val.apply_of_mapsTo (Val.isSingleValuedFn_update hsv k newV) hm1
  · have hno1 : ¬ ∃ w, Val.mapsTo (Val.update f k newV) k' w := by
      rintro ⟨w, hw⟩
      exact hmem ((Val.domain_update hsv.1 k newV) ▸ ((Val.mem_domain_iff (Val.isFn_update hsv.1 k newV) k').mpr ⟨w, hw⟩))
    have hno0 : ¬ ∃ w, Val.mapsTo f k' w := fun h => hmem ((Val.mem_domain_iff hsv.1 k').mpr h)
    have hl1 : Val.fnLookup (Val.update f k newV) k' = none := by
      unfold Val.fnLookup
      have hn : ¬ ∃ v, Val.mapsTo (Val.update f k newV) k' v ∧ ∀ w, Val.mapsTo (Val.update f k newV) k' w → w = v :=
        fun ⟨v, hv, _⟩ => hno1 ⟨v, hv⟩
      simp [hn]
    have hl0 : Val.fnLookup f k' = none := by
      unfold Val.fnLookup
      have hn : ¬ ∃ v, Val.mapsTo f k' v ∧ ∀ w, Val.mapsTo f k' w → w = v :=
        fun ⟨v, hv, _⟩ => hno0 ⟨v, hv⟩
      simp [hn]
    simp [Val.apply, hl1, hl0]

/-- Order-dependent fresh-slot allocator over an arbitrary un-permuted ranking
`valRank : RawVal (Key sizes) A → Nat`:
  IF \E k \in K : tbl[k] = v
  THEN CHOOSE k \in K : tbl[k] = v
  ELSE CHOOSE k \in K : tbl[k] = emptyV -/
def allocKey {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (g0 : Fin d) (valRank : RawVal (Key sizes) A → Nat)
    (tbl emptyV v : Val sizes A) : Option (Fin (sizes g0)) := by
  classical
  let hitCands := (List.finRange (sizes g0)).filter (fun k => decide (Val.apply tbl (Val.key ⟨g0, k⟩) = v))
  match ChooseSymPrelude.chooseMinBy (fun k => valRank (.key ⟨g0, k⟩)) hitCands with
  | some k => exact some k
  | none =>
      let freeCands := (List.finRange (sizes g0)).filter (fun k => decide (Val.apply tbl (Val.key ⟨g0, k⟩) = emptyV))
      exact ChooseSymPrelude.chooseMinBy (fun k => valRank (.key ⟨g0, k⟩)) freeCands

theorem allocKey_spec {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (g0 : Fin d) (valRank : RawVal (Key sizes) A → Nat)
    (tbl emptyV v : Val sizes A) {k : Fin (sizes g0)}
    (h : allocKey g0 valRank tbl emptyV v = some k) :
    Val.apply tbl (Val.key ⟨g0, k⟩) = v ∨
      ((∀ k' : Fin (sizes g0), Val.apply tbl (Val.key ⟨g0, k'⟩) ≠ v) ∧
       Val.apply tbl (Val.key ⟨g0, k⟩) = emptyV) := by
  classical
  unfold allocKey at h
  dsimp only [] at h
  cases hh : ChooseSymPrelude.chooseMinBy (fun k => valRank (.key ⟨g0, k⟩))
      ((List.finRange (sizes g0)).filter (fun k => decide (Val.apply tbl (Val.key ⟨g0, k⟩) = v))) with
  | some k0 =>
    rw [hh] at h
    injection h with hk
    subst hk
    left
    have hmem := List.mem_filter.mp (ChooseSymPrelude.chooseMinBy_mem _ hh)
    exact of_decide_eq_true hmem.2
  | none =>
    rw [hh] at h
    right
    have hnil := (ChooseSymPrelude.chooseMinBy_eq_none _ _).mp hh
    have hno : ∀ k' : Fin (sizes g0), Val.apply tbl (Val.key ⟨g0, k'⟩) ≠ v := by
      intro k' heq
      have hmem : k' ∈ (List.finRange (sizes g0)).filter (fun k => decide (Val.apply tbl (Val.key ⟨g0, k⟩) = v)) :=
        List.mem_filter.mpr ⟨List.mem_finRange k', decide_eq_true heq⟩
      rw [hnil] at hmem
      exact List.not_mem_nil hmem
    have hmem := List.mem_filter.mp (ChooseSymPrelude.chooseMinBy_mem _ h)
    exact ⟨hno, of_decide_eq_true hmem.2⟩

theorem allocKey_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (g0 : Fin d) (valRank : RawVal (Key sizes) A → Nat)
    (p : GroupPerm sizes) (tbl emptyV v : Val sizes A)
    (hinj : ∀ k1 k2 : Fin (sizes g0), Val.apply tbl (Val.key ⟨g0, k1⟩) ≠ emptyV →
      Val.apply tbl (Val.key ⟨g0, k1⟩) = Val.apply tbl (Val.key ⟨g0, k2⟩) → k1 = k2)
    (hne : v ≠ emptyV) (hempty : renameVal p emptyV = emptyV)
    {k0 : Fin (sizes g0)} (h : allocKey g0 valRank tbl emptyV v = some k0) :
    ∃ k1 : Fin (sizes g0),
      allocKey g0 valRank (renameVal p tbl) emptyV (renameVal p v) = some k1 ∧
      ((Val.apply tbl (Val.key ⟨g0, k0⟩) = v ∧ k1 = (p g0).toFun k0) ∨
       (Val.apply (renameVal p tbl) (Val.key ⟨g0, (p g0).toFun k0⟩) = emptyV ∧
        Val.apply (renameVal p tbl) (Val.key ⟨g0, k1⟩) = emptyV)) := by
  classical
  have happ : ∀ k : Fin (sizes g0),
      Val.apply (renameVal p tbl) (Val.key ⟨g0, (p g0).toFun k⟩) =
        renameVal p (Val.apply tbl (Val.key ⟨g0, k⟩)) := fun k => by
    have hkey : Val.key (A := A) ⟨g0, (p g0).toFun k⟩ = renameVal p (Val.key ⟨g0, k⟩) :=
      (Val.rename_key p ⟨g0, k⟩).symm
    rw [hkey, Val.apply_rename]
  rcases allocKey_spec g0 valRank tbl emptyV v h with hhit | ⟨hnohit, hfree⟩
  · let hitCands' := (List.finRange (sizes g0)).filter (fun k => decide (Val.apply (renameVal p tbl) (Val.key ⟨g0, k⟩) = renameVal p v))
    have hmem' : (p g0).toFun k0 ∈ hitCands' :=
      List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (by rw [happ k0, hhit])⟩
    have hne_nil : hitCands' ≠ [] := fun hnil => by rw [hnil] at hmem'; exact List.not_mem_nil hmem'
    cases hc : ChooseSymPrelude.chooseMinBy (fun k => valRank (.key ⟨g0, k⟩)) hitCands' with
    | none => exact absurd ((ChooseSymPrelude.chooseMinBy_eq_none _ _).mp hc) hne_nil
    | some k1 =>
      have hk1_eq : Val.apply (renameVal p tbl) (Val.key ⟨g0, k1⟩) = renameVal p v :=
        of_decide_eq_true (List.mem_filter.mp (ChooseSymPrelude.chooseMinBy_mem _ hc)).2
      have hk1_inv : Val.apply tbl (Val.key ⟨g0, (p g0).invFun k1⟩) = v := by
        have h1 := happ ((p g0).invFun k1)
        rw [(p g0).right k1, hk1_eq] at h1
        exact (renameVal_injective p).mp h1.symm
      have heq_inv : k0 = (p g0).invFun k1 :=
        hinj k0 ((p g0).invFun k1) (hhit ▸ hne) (hhit.trans hk1_inv.symm)
      have hk1_is : k1 = (p g0).toFun k0 := by
        rw [heq_inv, (p g0).right]
      refine ⟨k1, ?_, Or.inl ⟨hhit, hk1_is⟩⟩
      unfold allocKey
      simp only [hitCands'] at hc
      simp only [hc]
  · let hitCands' := (List.finRange (sizes g0)).filter (fun k => decide (Val.apply (renameVal p tbl) (Val.key ⟨g0, k⟩) = renameVal p v))
    have hnil' : hitCands' = [] := List.eq_nil_iff_forall_not_mem.mpr fun k hk => by
      have heq : Val.apply (renameVal p tbl) (Val.key ⟨g0, k⟩) = renameVal p v :=
        of_decide_eq_true (List.mem_filter.mp hk).2
      have h1 := happ ((p g0).invFun k)
      rw [(p g0).right k, heq] at h1
      exact hnohit ((p g0).invFun k) ((renameVal_injective p).mp h1.symm)
    let freeCands' := (List.finRange (sizes g0)).filter (fun k => decide (Val.apply (renameVal p tbl) (Val.key ⟨g0, k⟩) = emptyV))
    have hpk0_empty : Val.apply (renameVal p tbl) (Val.key ⟨g0, (p g0).toFun k0⟩) = emptyV := by
      rw [happ k0, hfree, hempty]
    have hmem_free : (p g0).toFun k0 ∈ freeCands' :=
      List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hpk0_empty⟩
    have hfree_ne : freeCands' ≠ [] := fun hnil => by rw [hnil] at hmem_free; exact List.not_mem_nil hmem_free
    cases hc : ChooseSymPrelude.chooseMinBy (fun k => valRank (.key ⟨g0, k⟩)) freeCands' with
    | none => exact absurd ((ChooseSymPrelude.chooseMinBy_eq_none _ _).mp hc) hfree_ne
    | some k1 =>
      have hk1_empty : Val.apply (renameVal p tbl) (Val.key ⟨g0, k1⟩) = emptyV :=
        of_decide_eq_true (List.mem_filter.mp (ChooseSymPrelude.chooseMinBy_mem _ hc)).2
      refine ⟨k1, ?_, Or.inr ⟨hpk0_empty, hk1_empty⟩⟩
      unfold allocKey
      have hhit_none : ChooseSymPrelude.chooseMinBy (fun k => valRank (.key ⟨g0, k⟩)) hitCands' = none :=
        (ChooseSymPrelude.chooseMinBy_eq_none _ _).mpr hnil'
      simp only [hitCands', freeCands'] at hhit_none hc
      simp only [hhit_none, hc]

/-! ### Section 7: Soundness of Decidable Checkers -/

theorem Val.err_ne_atom {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (a : A) : (Val.err : Val sizes A) ≠ Val.atom a :=
  fun h => @Quotient.exact _ (valSetoid (Key sizes) A) .err (.atom a) h

theorem shiftEnv_push {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {delta cutoff : Nat} {env1 env2 : Env sizes A}
    (h : ∀ i, env2 (if i < cutoff then i else i + delta) = env1 i) (v : Val sizes A) :
    ∀ i, push env2 v (if i < cutoff + 1 then i else i + delta) = push env1 v i := by
  intro i
  cases i with
  | zero => simp [push]
  | succ j =>
    by_cases hlt : j < cutoff
    · have h1 : j + 1 < cutoff + 1 := Nat.succ_lt_succ hlt
      simp only [h1, ↓reduceIte, push]
      simpa only [hlt, ↓reduceIte] using h j
    · have h1 : ¬ (j + 1 < cutoff + 1) := fun hc => hlt (Nat.lt_of_succ_lt_succ hc)
      have heq : j + 1 + delta = (j + delta) + 1 := by omega
      simp only [h1, ↓reduceIte, heq, push]
      simpa only [hlt, ↓reduceIte] using h j

set_option maxHeartbeats 400000 in
mutual
theorem shiftExprAux_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (recFn : Val sizes A → Val sizes A)
    (delta : Nat) :
    ∀ (cutoff : Nat) (env1 env2 : Env sizes A),
      (∀ i, env2 (if i < cutoff then i else i + delta) = env1 i) →
      ∀ e : Expr d V,
        evalExprRec ops s t recFn env2 (shiftExprAux delta cutoff e) =
          evalExprRec ops s t recFn env1 e
  | _, _, _, _, .err => rfl
  | _, _, _, _, .atom _ => rfl
  | _, _, _, _, .var _ => rfl
  | _, _, _, _, .primeVar _ => rfl
  | cutoff, env1, env2, henv, .localVar idx => henv idx
  | _, _, _, _, .groupSet _ => rfl
  | c, e1, e2, h, .seqLit es => congrArg Val.seq (shiftExprListAux_eval ops s t recFn delta c e1 e2 h es)
  | c, e1, e2, h, .setEnum es => congrArg Val.set (shiftExprListAux_eval ops s t recFn delta c e1 e2 h es)
  | c, e1, e2, h, .recLit fs => congrArg Val.fn (shiftRecFieldsAux_eval ops s t recFn delta c e1 e2 h fs)
  | c, e1, e2, h, .colonGt a b => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
  | c, e1, e2, h, .atAt a b => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
  | c, e1, e2, h, .fnApp a b => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
  | c, e1, e2, h, .domain a => congrArg Val.domain (shiftExprAux_eval ops s t recFn delta c e1 e2 h a)
  | c, e1, e2, h, .except a b r => by
    have ha : evalExprRec ops s t recFn e2 (shiftExprAux delta c a) = evalExprRec ops s t recFn e1 a :=
      shiftExprAux_eval ops s t recFn delta c e1 e2 h a
    have hb : evalExprRec ops s t recFn e2 (shiftExprAux delta c b) = evalExprRec ops s t recFn e1 b :=
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b
    have hr : ∀ old, evalExprRec ops s t recFn (push e2 old) (shiftExprAux delta (c + 1) r) =
        evalExprRec ops s t recFn (push e1 old) r := fun old =>
      shiftExprAux_eval ops s t recFn delta (c + 1) (push e1 old) (push e2 old) (shiftEnv_push h old) r
    change @ite _ (Val.isFn (evalExprRec ops s t recFn e2 (shiftExprAux delta c a))) (Classical.propDecidable _)
        (match Val.fnLookup (evalExprRec ops s t recFn e2 (shiftExprAux delta c a))
            (evalExprRec ops s t recFn e2 (shiftExprAux delta c b)) with
         | some old => Val.update (evalExprRec ops s t recFn e2 (shiftExprAux delta c a))
             (evalExprRec ops s t recFn e2 (shiftExprAux delta c b))
             (evalExprRec ops s t recFn (push e2 old) (shiftExprAux delta (c + 1) r))
         | none => evalExprRec ops s t recFn e2 (shiftExprAux delta c a)) Val.err =
      @ite _ (Val.isFn (evalExprRec ops s t recFn e1 a)) (Classical.propDecidable _)
        (match Val.fnLookup (evalExprRec ops s t recFn e1 a) (evalExprRec ops s t recFn e1 b) with
         | some old => Val.update (evalExprRec ops s t recFn e1 a) (evalExprRec ops s t recFn e1 b)
             (evalExprRec ops s t recFn (push e1 old) r)
         | none => evalExprRec ops s t recFn e1 a) Val.err
    rw [ha, hb]
    by_cases hfn : Val.isFn (evalExprRec ops s t recFn e1 a)
    · simp only [hfn, ↓reduceIte]
      cases hlk : Val.fnLookup (evalExprRec ops s t recFn e1 a) (evalExprRec ops s t recFn e1 b) with
      | none => rfl
      | some old => simp only [hr old]
    · simp only [hfn, ↓reduceIte]
  | c, e1, e2, h, .fnConstruct dm bd => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h dm]
    congr 1; funext v
    exact shiftExprAux_eval ops s t recFn delta (c + 1) (push e1 v) (push e2 v) (shiftEnv_push h v) bd
  | c, e1, e2, h, .setFilter dm p => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h dm]
    congr 1; funext v
    exact propext (shiftFormAux_eval ops s t recFn delta (c + 1) (push e1 v) (push e2 v) (shiftEnv_push h v) p)
  | c, e1, e2, h, .setMap dm bd => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h dm]
    congr 1; funext v
    exact shiftExprAux_eval ops s t recFn delta (c + 1) (push e1 v) (push e2 v) (shiftEnv_push h v) bd
  | c, e1, e2, h, .cup a b => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
  | c, e1, e2, h, .cap a b => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
  | c, e1, e2, h, .setMinus a b => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
  | c, e1, e2, h, .union a => congrArg Val.union (shiftExprAux_eval ops s t recFn delta c e1 e2 h a)
  | c, e1, e2, h, .powerset a => congrArg Val.powerset (shiftExprAux_eval ops s t recFn delta c e1 e2 h a)
  | c, e1, e2, h, .cartesian es => congrArg cartSet (shiftExprListAux_eval ops s t recFn delta c e1 e2 h es)
  | c, e1, e2, h, .fnSet a b => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
  | c, e1, e2, h, .recSet fs => congrArg Val.recSet (shiftRecSetPairsAux_eval ops s t recFn delta c e1 e2 h fs)
  | c, e1, e2, h, .card a => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a]
  | c, e1, e2, h, .len a => congrArg Val.len (shiftExprAux_eval ops s t recFn delta c e1 e2 h a)
  | c, e1, e2, h, .head a => congrArg Val.head (shiftExprAux_eval ops s t recFn delta c e1 e2 h a)
  | c, e1, e2, h, .tail a => congrArg Val.tail (shiftExprAux_eval ops s t recFn delta c e1 e2 h a)
  | c, e1, e2, h, .append a b => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
  | c, e1, e2, h, .concat a b => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
  | c, e1, e2, h, .subseq a b k => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b, shiftExprAux_eval ops s t recFn delta c e1 e2 h k]
  | c, e1, e2, h, .selectSeq a p => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a]
    congr 1; funext v
    exact propext (shiftFormAux_eval ops s t recFn delta (c + 1) (push e1 v) (push e2 v) (shiftEnv_push h v) p)
  | c, e1, e2, h, .foldSeq r od a b st => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
    congr 1; funext x acc
    exact shiftExprAux_eval ops s t recFn delta (c + 2) (push (push e1 acc) x) (push (push e2 acc) x)
      (shiftEnv_push (shiftEnv_push h acc) x) st
  | c, e1, e2, h, .foldSetAC op dm b el => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h dm,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
    congr 1; funext v
    exact shiftExprAux_eval ops s t recFn delta (c + 1) (push e1 v) (push e2 v) (shiftEnv_push h v) el
  | c, e1, e2, h, .copiesIn a b => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
  | c, e1, e2, h, .bagCup a b => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
  | c, e1, e2, h, .bagDiff a b => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
  | c, e1, e2, h, .bagUnion a => congrArg (Val.bagUnion ops) (shiftExprAux_eval ops s t recFn delta c e1 e2 h a)
  | c, e1, e2, h, .bagCard a => congrArg (Val.bagCard ops) (shiftExprAux_eval ops s t recFn delta c e1 e2 h a)
  | c, e1, e2, h, .bagOfAll a b => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a]
    have hf : (fun v => evalExprRec ops s t recFn (push e2 v) (shiftExprAux delta (c + 1) b)) =
        (fun v => evalExprRec ops s t recFn (push e1 v) b) := funext fun v =>
      shiftExprAux_eval ops s t recFn delta (c + 1) (push e1 v) (push e2 v) (shiftEnv_push h v) b
    rw [hf]
  | c, e1, e2, h, .foldBag op a b => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
  | c, e1, e2, h, .ite cond y n => by
    change @ite _ (evalFormRec ops s t recFn e2 (shiftFormAux delta c cond)) (Classical.propDecidable _)
        (evalExprRec ops s t recFn e2 (shiftExprAux delta c y))
        (evalExprRec ops s t recFn e2 (shiftExprAux delta c n)) =
      @ite _ (evalFormRec ops s t recFn e1 cond) (Classical.propDecidable _)
        (evalExprRec ops s t recFn e1 y) (evalExprRec ops s t recFn e1 n)
    rw [propext (shiftFormAux_eval ops s t recFn delta c e1 e2 h cond),
      shiftExprAux_eval ops s t recFn delta c e1 e2 h y, shiftExprAux_eval ops s t recFn delta c e1 e2 h n]
  | c, e1, e2, h, .letBind v bd => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h v]
    exact shiftExprAux_eval ops s t recFn delta (c + 1)
      (push e1 (evalExprRec ops s t recFn e1 v)) (push e2 (evalExprRec ops s t recFn e1 v))
      (shiftEnv_push h _) bd
  | c, e1, e2, h, .ofForm f => by
    change Val.atom (ops.boolAtom (@decide (evalFormRec ops s t recFn e2 (shiftFormAux delta c f)) (Classical.propDecidable _))) =
      Val.atom (ops.boolAtom (@decide (evalFormRec ops s t recFn e1 f) (Classical.propDecidable _)))
    rw [propext (shiftFormAux_eval ops s t recFn delta c e1 e2 h f)]
  | c, e1, e2, h, .atomOp _ es => by
    simp only [shiftExprAux, evalExprRec, shiftExprListAux_eval ops s t recFn delta c e1 e2 h es]
  | c, e1, e2, h, .atomSetOp _ es => by
    simp only [shiftExprAux, evalExprRec, shiftExprListAux_eval ops s t recFn delta c e1 e2 h es]
  | c, e1, e2, h, .atomSetAgg id a => by
    have ha := shiftExprAux_eval ops s t recFn delta c e1 e2 h a
    change @ite _ (Val.allAtoms (evalExprRec ops s t recFn e2 (shiftExprAux delta c a))) (Classical.propDecidable _)
        (Val.atom (ops.atomSetAgg id (fun a1 => Val.mem (Val.atom a1) (evalExprRec ops s t recFn e2 (shiftExprAux delta c a))))) Val.err =
      @ite _ (Val.allAtoms (evalExprRec ops s t recFn e1 a)) (Classical.propDecidable _)
        (Val.atom (ops.atomSetAgg id (fun a1 => Val.mem (Val.atom a1) (evalExprRec ops s t recFn e1 a)))) Val.err
    rw [ha]
  | c, e1, e2, h, .atomChoose dm p => by
    have hdm := shiftExprAux_eval ops s t recFn delta c e1 e2 h dm
    change @ite _ (Val.allAtoms (evalExprRec ops s t recFn e2 (shiftExprAux delta c dm))) (Classical.propDecidable _)
        (Val.atom (ops.chooseAtom (fun a => Val.mem (Val.atom a) (evalExprRec ops s t recFn e2 (shiftExprAux delta c dm)) ∧
          evalFormRec ops s t recFn (push e2 (Val.atom a)) (shiftFormAux delta (c + 1) p)))) Val.err =
      @ite _ (Val.allAtoms (evalExprRec ops s t recFn e1 dm)) (Classical.propDecidable _)
        (Val.atom (ops.chooseAtom (fun a => Val.mem (Val.atom a) (evalExprRec ops s t recFn e1 dm) ∧
          evalFormRec ops s t recFn (push e1 (Val.atom a)) p))) Val.err
    rw [hdm]
    have hp : (fun a => Val.mem (Val.atom a) (evalExprRec ops s t recFn e1 dm) ∧
        evalFormRec ops s t recFn (push e2 (Val.atom a)) (shiftFormAux delta (c + 1) p)) =
        (fun a => Val.mem (Val.atom a) (evalExprRec ops s t recFn e1 dm) ∧
        evalFormRec ops s t recFn (push e1 (Val.atom a)) p) := funext fun a =>
      congrArg (Val.mem (Val.atom a) _ ∧ ·)
        (propext (shiftFormAux_eval ops s t recFn delta (c + 1) (push e1 (Val.atom a)) (push e2 (Val.atom a)) (shiftEnv_push h _) p))
    rw [hp]
  | c, e1, e2, h, .chooseKeyFree dm p => by
    have hdm := shiftExprAux_eval ops s t recFn delta c e1 e2 h dm
    change @ite _ (Val.allKeyFree (evalExprRec ops s t recFn e2 (shiftExprAux delta c dm))) (Classical.propDecidable _)
        (liftKeyFree (ops.chooseKeyFree (fun r =>
          Val.mem (liftKeyFree r) (evalExprRec ops s t recFn e2 (shiftExprAux delta c dm)) ∧
            evalFormRec ops s t recFn (push e2 (liftKeyFree r)) (shiftFormAux delta (c + 1) p)))) Val.err =
      @ite _ (Val.allKeyFree (evalExprRec ops s t recFn e1 dm)) (Classical.propDecidable _)
        (liftKeyFree (ops.chooseKeyFree (fun r =>
          Val.mem (liftKeyFree r) (evalExprRec ops s t recFn e1 dm) ∧
            evalFormRec ops s t recFn (push e1 (liftKeyFree r)) p))) Val.err
    rw [hdm]
    have hp : (fun r => Val.mem (liftKeyFree r) (evalExprRec ops s t recFn e1 dm) ∧
        evalFormRec ops s t recFn (push e2 (liftKeyFree r)) (shiftFormAux delta (c + 1) p)) =
        (fun r => Val.mem (liftKeyFree r) (evalExprRec ops s t recFn e1 dm) ∧
        evalFormRec ops s t recFn (push e1 (liftKeyFree r)) p) := funext fun r =>
      congrArg (Val.mem (liftKeyFree r) _ ∧ ·)
        (propext (shiftFormAux_eval ops s t recFn delta (c + 1) (push e1 (liftKeyFree r)) (push e2 (liftKeyFree r)) (shiftEnv_push h _) p))
    rw [hp]
  | c, e1, e2, h, .fixSet b i st => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h i]
    have hst : (fun v => evalExprRec ops s t recFn (push e2 v) (shiftExprAux delta (c + 1) st)) =
        (fun v => evalExprRec ops s t recFn (push e1 v) st) := funext fun v =>
      shiftExprAux_eval ops s t recFn delta (c + 1) (push e1 v) (push e2 v) (shiftEnv_push h v) st
    rw [hst]
  | c, e1, e2, h, .iterRec fu i cond st bs => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h i]
    have hc : (fun v => evalFormRec ops s t recFn (push e2 v) (shiftFormAux delta (c + 1) cond)) =
        (fun v => evalFormRec ops s t recFn (push e1 v) cond) := funext fun v =>
      propext (shiftFormAux_eval ops s t recFn delta (c + 1) (push e1 v) (push e2 v) (shiftEnv_push h v) cond)
    have hst : (fun v => evalExprRec ops s t recFn (push e2 v) (shiftExprAux delta (c + 1) st)) =
        (fun v => evalExprRec ops s t recFn (push e1 v) st) := funext fun v =>
      shiftExprAux_eval ops s t recFn delta (c + 1) (push e1 v) (push e2 v) (shiftEnv_push h v) st
    have hbs : (fun v => evalExprRec ops s t recFn (push e2 v) (shiftExprAux delta (c + 1) bs)) =
        (fun v => evalExprRec ops s t recFn (push e1 v) bs) := funext fun v =>
      shiftExprAux_eval ops s t recFn delta (c + 1) (push e1 v) (push e2 v) (shiftEnv_push h v) bs
    rw [hc, hst, hbs]
  | c, e1, e2, h, .letRec fu i bd => by
    simp only [shiftExprAux, evalExprRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h i]
    have hbd : (fun f v => evalExprRec ops s t f (push e2 v) (shiftExprAux delta (c + 1) bd)) =
        (fun f v => evalExprRec ops s t f (push e1 v) bd) := funext fun f => funext fun v =>
      shiftExprAux_eval ops s t f delta (c + 1) (push e1 v) (push e2 v) (shiftEnv_push h v) bd
    rw [hbd]
  | c, e1, e2, h, .recCall a => congrArg recFn (shiftExprAux_eval ops s t recFn delta c e1 e2 h a)

theorem shiftExprListAux_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (recFn : Val sizes A → Val sizes A)
    (delta : Nat) :
    ∀ (cutoff : Nat) (env1 env2 : Env sizes A),
      (∀ i, env2 (if i < cutoff then i else i + delta) = env1 i) →
      ∀ es : List (Expr d V),
        evalExprListRec ops s t recFn env2 (shiftExprListAux delta cutoff es) =
          evalExprListRec ops s t recFn env1 es
  | _, _, _, _, [] => rfl
  | c, e1, e2, h, a :: as => by
    simp only [shiftExprListAux, evalExprListRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprListAux_eval ops s t recFn delta c e1 e2 h as]

theorem shiftRecFieldsAux_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (recFn : Val sizes A → Val sizes A)
    (delta : Nat) :
    ∀ (cutoff : Nat) (env1 env2 : Env sizes A),
      (∀ i, env2 (if i < cutoff then i else i + delta) = env1 i) →
      ∀ fs : List (Nat × Expr d V),
        evalRecPairsRec ops s t recFn env2 (shiftRecFieldsAux delta cutoff fs) =
          evalRecPairsRec ops s t recFn env1 fs
  | _, _, _, _, [] => rfl
  | c, e1, e2, h, (fid, a) :: fs => by
    simp only [shiftRecFieldsAux, evalRecPairsRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftRecFieldsAux_eval ops s t recFn delta c e1 e2 h fs]

theorem shiftRecSetPairsAux_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (recFn : Val sizes A → Val sizes A)
    (delta : Nat) :
    ∀ (cutoff : Nat) (env1 env2 : Env sizes A),
      (∀ i, env2 (if i < cutoff then i else i + delta) = env1 i) →
      ∀ fs : List (Nat × Expr d V),
        evalRecSetPairsRec ops s t recFn env2 (shiftRecFieldsAux delta cutoff fs) =
          evalRecSetPairsRec ops s t recFn env1 fs
  | _, _, _, _, [] => rfl
  | c, e1, e2, h, (fid, a) :: fs => by
    simp only [shiftRecFieldsAux, evalRecSetPairsRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftRecSetPairsAux_eval ops s t recFn delta c e1 e2 h fs]

theorem shiftFormAux_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (recFn : Val sizes A → Val sizes A)
    (delta : Nat) :
    ∀ (cutoff : Nat) (env1 env2 : Env sizes A),
      (∀ i, env2 (if i < cutoff then i else i + delta) = env1 i) →
      ∀ f : Form d V,
        evalFormRec ops s t recFn env2 (shiftFormAux delta cutoff f) ↔
          evalFormRec ops s t recFn env1 f
  | _, _, _, _, .truth _ => Iff.rfl
  | c, e1, e2, h, .ofExpr a => by
    simp only [shiftFormAux, evalFormRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a]
  | c, e1, e2, h, .eq a b => by
    simp only [shiftFormAux, evalFormRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
  | c, e1, e2, h, .mem a sp => by
    simp only [shiftFormAux, evalFormRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a]
    exact shiftSetPredAux_eval ops s t recFn delta c e1 e2 h sp _
  | c, e1, e2, h, .subsetEq a sp => by
    simp only [shiftFormAux, evalFormRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a]
    exact and_congr Iff.rfl (forall_congr' fun v => imp_congr Iff.rfl (shiftSetPredAux_eval ops s t recFn delta c e1 e2 h sp v))
  | c, e1, e2, h, .isFiniteSet a => by
    simp only [shiftFormAux, evalFormRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a]
  | c, e1, e2, h, .isABag a => by
    simp only [shiftFormAux, evalFormRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a]
  | c, e1, e2, h, .bagIn a b => by
    simp only [shiftFormAux, evalFormRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
  | c, e1, e2, h, .sqSubseteq a b => by
    simp only [shiftFormAux, evalFormRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a,
      shiftExprAux_eval ops s t recFn delta c e1 e2 h b]
  | c, e1, e2, h, .conj a b =>
    and_congr (shiftFormAux_eval ops s t recFn delta c e1 e2 h a) (shiftFormAux_eval ops s t recFn delta c e1 e2 h b)
  | c, e1, e2, h, .disj a b =>
    or_congr (shiftFormAux_eval ops s t recFn delta c e1 e2 h a) (shiftFormAux_eval ops s t recFn delta c e1 e2 h b)
  | c, e1, e2, h, .neg a => not_congr (shiftFormAux_eval ops s t recFn delta c e1 e2 h a)
  | c, e1, e2, h, .impl a b =>
    imp_congr (shiftFormAux_eval ops s t recFn delta c e1 e2 h a) (shiftFormAux_eval ops s t recFn delta c e1 e2 h b)
  | c, e1, e2, h, .iff a b =>
    iff_congr (shiftFormAux_eval ops s t recFn delta c e1 e2 h a) (shiftFormAux_eval ops s t recFn delta c e1 e2 h b)
  | c, e1, e2, h, .ite cond y n =>
    or_congr (and_congr (shiftFormAux_eval ops s t recFn delta c e1 e2 h cond) (shiftFormAux_eval ops s t recFn delta c e1 e2 h y))
      (and_congr (not_congr (shiftFormAux_eval ops s t recFn delta c e1 e2 h cond)) (shiftFormAux_eval ops s t recFn delta c e1 e2 h n))
  | c, e1, e2, h, .letBind v bd => by
    simp only [shiftFormAux, evalFormRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h v]
    exact shiftFormAux_eval ops s t recFn delta (c + 1)
      (push e1 (evalExprRec ops s t recFn e1 v)) (push e2 (evalExprRec ops s t recFn e1 v))
      (shiftEnv_push h _) bd
  | c, e1, e2, h, .all dm bd =>
    forall_congr' fun v => imp_congr (shiftSetPredAux_eval ops s t recFn delta c e1 e2 h dm v)
      (shiftFormAux_eval ops s t recFn delta (c + 1) (push e1 v) (push e2 v) (shiftEnv_push h v) bd)
  | c, e1, e2, h, .some dm bd =>
    exists_congr fun v => and_congr (shiftSetPredAux_eval ops s t recFn delta c e1 e2 h dm v)
      (shiftFormAux_eval ops s t recFn delta (c + 1) (push e1 v) (push e2 v) (shiftEnv_push h v) bd)
  | c, e1, e2, h, .atomRel _ es => by
    simp only [shiftFormAux, evalFormRec, shiftExprListAux_eval ops s t recFn delta c e1 e2 h es]

theorem shiftSetPredAux_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (recFn : Val sizes A → Val sizes A)
    (delta : Nat) :
    ∀ (cutoff : Nat) (env1 env2 : Env sizes A),
      (∀ i, env2 (if i < cutoff then i else i + delta) = env1 i) →
      ∀ (sp : SetPred d V) (v : Val sizes A),
        evalSetPredRec ops s t recFn env2 (shiftSetPredAux delta cutoff sp) v ↔
          evalSetPredRec ops s t recFn env1 sp v
  | c, e1, e2, h, .expr a, v => by
    simp only [shiftSetPredAux, evalSetPredRec, shiftExprAux_eval ops s t recFn delta c e1 e2 h a]
  | _, _, _, _, .atomPred _, _ => Iff.rfl
  | _, _, _, _, .group _, _ => Iff.rfl
  | c, e1, e2, h, .enum es, v => by
    simp only [shiftSetPredAux, evalSetPredRec, shiftExprListAux_eval ops s t recFn delta c e1 e2 h es]
  | c, e1, e2, h, .cup a b, v =>
    or_congr (shiftSetPredAux_eval ops s t recFn delta c e1 e2 h a v) (shiftSetPredAux_eval ops s t recFn delta c e1 e2 h b v)
  | c, e1, e2, h, .cap a b, v =>
    and_congr (shiftSetPredAux_eval ops s t recFn delta c e1 e2 h a v) (shiftSetPredAux_eval ops s t recFn delta c e1 e2 h b v)
  | c, e1, e2, h, .diff a b, v =>
    and_congr (shiftSetPredAux_eval ops s t recFn delta c e1 e2 h a v) (not_congr (shiftSetPredAux_eval ops s t recFn delta c e1 e2 h b v))
  | c, e1, e2, h, .subset p, v =>
    and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl (shiftSetPredAux_eval ops s t recFn delta c e1 e2 h p x))
  | c, e1, e2, h, .seq p, v => by
    simp only [shiftSetPredAux, evalSetPredRec]
    cases Val.seqElems v with
    | none => exact Iff.rfl
    | some xs => exact forall_congr' fun x => imp_congr Iff.rfl (shiftSetPredAux_eval ops s t recFn delta c e1 e2 h p x)
  | c, e1, e2, h, .times ps, v => by
    simp only [shiftSetPredAux, evalSetPredRec]
    cases Val.seqElems v with
    | none => exact Iff.rfl
    | some xs => exact shiftSetPredListAux_eval ops s t recFn delta c e1 e2 h ps xs
  | c, e1, e2, h, .fnSet a b, v =>
    and_congr Iff.rfl (and_congr
      (forall_congr' fun k => iff_congr Iff.rfl (shiftSetPredAux_eval ops s t recFn delta c e1 e2 h a k))
      (forall_congr' fun k => forall_congr' fun w => imp_congr Iff.rfl (shiftSetPredAux_eval ops s t recFn delta c e1 e2 h b w)))
  | c, e1, e2, h, .recSet fs, v => by
    simp only [shiftSetPredAux, evalSetPredRec]
    have hfst : ∀ k : Val sizes A, (∃ f ∈ shiftRecSetFieldsAux delta c fs, k = Val.atom (ops.atomVal f.1)) ↔
        (∃ f ∈ fs, k = Val.atom (ops.atomVal f.1)) := fun k => by
      induction fs with
      | nil => simp [shiftRecSetFieldsAux]
      | cons hd tl ih =>
        rcases hd with ⟨fid, sp⟩
        simp only [shiftRecSetFieldsAux, List.mem_cons, exists_eq_or_imp]
        exact or_congr Iff.rfl ih
    exact and_congr Iff.rfl (and_congr (forall_congr' fun k => forall_congr' fun _ => imp_congr Iff.rfl (hfst k))
      (shiftRecSetFieldsAux_eval ops s t recFn delta c e1 e2 h fs v))
  | c, e1, e2, h, .filter dm p, v =>
    and_congr (shiftSetPredAux_eval ops s t recFn delta c e1 e2 h dm v)
      (shiftFormAux_eval ops s t recFn delta (c + 1) (push e1 v) (push e2 v) (shiftEnv_push h v) p)

theorem shiftSetPredListAux_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (recFn : Val sizes A → Val sizes A)
    (delta : Nat) :
    ∀ (cutoff : Nat) (env1 env2 : Env sizes A),
      (∀ i, env2 (if i < cutoff then i else i + delta) = env1 i) →
      ∀ (ps : List (SetPred d V)) (xs : List (Val sizes A)),
        evalSetPredListRec ops s t recFn env2 (shiftSetPredListAux delta cutoff ps) xs ↔
          evalSetPredListRec ops s t recFn env1 ps xs
  | _, _, _, _, [], [] => Iff.rfl
  | c, e1, e2, h, p :: ps, x :: xs =>
    and_congr (shiftSetPredAux_eval ops s t recFn delta c e1 e2 h p x)
      (shiftSetPredListAux_eval ops s t recFn delta c e1 e2 h ps xs)
  | _, _, _, _, [], _ :: _ => Iff.rfl
  | _, _, _, _, _ :: _, [] => Iff.rfl

theorem shiftRecSetFieldsAux_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (recFn : Val sizes A → Val sizes A)
    (delta : Nat) :
    ∀ (cutoff : Nat) (env1 env2 : Env sizes A),
      (∀ i, env2 (if i < cutoff then i else i + delta) = env1 i) →
      ∀ (fs : List (Nat × SetPred d V)) (v : Val sizes A),
        evalRecSetPredsRec ops s t recFn env2 (shiftRecSetFieldsAux delta cutoff fs) v ↔
          evalRecSetPredsRec ops s t recFn env1 fs v
  | _, _, _, _, [], _ => Iff.rfl
  | c, e1, e2, h, (_, sp) :: fs, v =>
    and_congr Iff.rfl (and_congr
      (forall_congr' fun w => imp_congr Iff.rfl (shiftSetPredAux_eval ops s t recFn delta c e1 e2 h sp w))
      (shiftRecSetFieldsAux_eval ops s t recFn delta c e1 e2 h fs v))
end

theorem shiftExpr_eval_push {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A) (w : Val sizes A) (e : Expr d V) :
    evalExpr ops s t (push env w) (shiftExpr 1 e) = evalExpr ops s t env e :=
  shiftExprAux_eval ops s t _ 1 0 env (push env w) (fun i => by simp [push]) e

theorem shiftExpr_eval_push2 {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A) (w1 w2 : Val sizes A) (e : Expr d V) :
    evalExpr ops s t (push (push env w1) w2) (shiftExpr 2 e) = evalExpr ops s t env e :=
  shiftExprAux_eval ops s t _ 2 0 env (push (push env w1) w2) (fun i => by simp [push]) e

theorem shiftExpr_eval_push3 {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A) (w1 w2 w3 : Val sizes A) (e : Expr d V) :
    evalExpr ops s t (push (push (push env w1) w2) w3) (shiftExpr 3 e) = evalExpr ops s t env e :=
  shiftExprAux_eval ops s t _ 3 0 env (push (push (push env w1) w2) w3) (fun i => by simp [push]) e

theorem shiftForm_eval_push {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A) (w : Val sizes A) (f : Form d V) :
    evalForm ops s t (push env w) (shiftForm 1 f) ↔ evalForm ops s t env f :=
  shiftFormAux_eval ops s t _ 1 0 env (push env w) (fun i => by simp [push]) f

theorem shiftForm_eval_push2 {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A) (w1 w2 : Val sizes A) (f : Form d V) :
    evalForm ops s t (push (push env w1) w2) (shiftForm 2 f) ↔ evalForm ops s t env f :=
  shiftFormAux_eval ops s t _ 2 0 env (push (push env w1) w2) (fun i => by simp [push]) f

set_option maxHeartbeats 400000 in
mutual
theorem exprNoVarPred_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (bad : V → Bool) {s1 t1 s2 t2 : State V sizes A}
    (hag : ∀ v, bad v = false → s1 v = s2 v ∧ t1 v = t2 v)
    (recFn : Val sizes A → Val sizes A) :
    ∀ (env : Env sizes A) (e : Expr d V), exprNoVarPred bad e = true →
      evalExprRec ops s1 t1 recFn env e = evalExprRec ops s2 t2 recFn env e
  | _, .err, _ => rfl
  | _, .atom _, _ => rfl
  | _, .var v, h => by
    simp only [exprNoVarPred, Bool.not_eq_true'] at h
    exact (hag v h).1
  | _, .primeVar v, h => by
    simp only [exprNoVarPred, Bool.not_eq_true'] at h
    exact (hag v h).2
  | _, .localVar _, _ => rfl
  | _, .groupSet _, _ => rfl
  | env, .seqLit es, h => congrArg Val.seq (exprListNoVarPred_eval ops bad hag recFn env es h)
  | env, .setEnum es, h => congrArg Val.set (exprListNoVarPred_eval ops bad hag recFn env es h)
  | env, .recLit fs, h => congrArg Val.fn (recFieldsNoVarPred_eval ops bad hag recFn env fs h)
  | env, .colonGt a b, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1, exprNoVarPred_eval ops bad hag recFn env b h.2]
  | env, .atAt a b, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1, exprNoVarPred_eval ops bad hag recFn env b h.2]
  | env, .fnApp a b, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1, exprNoVarPred_eval ops bad hag recFn env b h.2]
  | env, .domain a, h => congrArg Val.domain (exprNoVarPred_eval ops bad hag recFn env a h)
  | env, .except a b r, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    have ha := exprNoVarPred_eval ops bad hag recFn env a h.1.1
    have hb := exprNoVarPred_eval ops bad hag recFn env b h.1.2
    have hr : ∀ old, evalExprRec ops s1 t1 recFn (push env old) r =
        evalExprRec ops s2 t2 recFn (push env old) r := fun old =>
      exprNoVarPred_eval ops bad hag recFn (push env old) r h.2
    change @ite _ (Val.isFn (evalExprRec ops s1 t1 recFn env a)) (Classical.propDecidable _)
        (match Val.fnLookup (evalExprRec ops s1 t1 recFn env a) (evalExprRec ops s1 t1 recFn env b) with
         | some old => Val.update (evalExprRec ops s1 t1 recFn env a) (evalExprRec ops s1 t1 recFn env b)
             (evalExprRec ops s1 t1 recFn (push env old) r)
         | none => evalExprRec ops s1 t1 recFn env a) Val.err =
      @ite _ (Val.isFn (evalExprRec ops s2 t2 recFn env a)) (Classical.propDecidable _)
        (match Val.fnLookup (evalExprRec ops s2 t2 recFn env a) (evalExprRec ops s2 t2 recFn env b) with
         | some old => Val.update (evalExprRec ops s2 t2 recFn env a) (evalExprRec ops s2 t2 recFn env b)
             (evalExprRec ops s2 t2 recFn (push env old) r)
         | none => evalExprRec ops s2 t2 recFn env a) Val.err
    rw [ha, hb]
    by_cases hfn : Val.isFn (evalExprRec ops s2 t2 recFn env a)
    · simp only [hfn, ↓reduceIte]
      cases hlk : Val.fnLookup (evalExprRec ops s2 t2 recFn env a) (evalExprRec ops s2 t2 recFn env b) with
      | none => rfl
      | some old => simp only [hr old]
    · simp only [hfn, ↓reduceIte]
  | env, .fnConstruct dm bd, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env dm h.1]
    congr 1; funext v
    exact exprNoVarPred_eval ops bad hag recFn (push env v) bd h.2
  | env, .setFilter dm p, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env dm h.1]
    congr 1; funext v
    exact propext (formNoVarPred_eval ops bad hag recFn (push env v) p h.2)
  | env, .setMap dm bd, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env dm h.1]
    congr 1; funext v
    exact exprNoVarPred_eval ops bad hag recFn (push env v) bd h.2
  | env, .cup a b, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1, exprNoVarPred_eval ops bad hag recFn env b h.2]
  | env, .cap a b, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1, exprNoVarPred_eval ops bad hag recFn env b h.2]
  | env, .setMinus a b, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1, exprNoVarPred_eval ops bad hag recFn env b h.2]
  | env, .union a, h => congrArg Val.union (exprNoVarPred_eval ops bad hag recFn env a h)
  | env, .powerset a, h => congrArg Val.powerset (exprNoVarPred_eval ops bad hag recFn env a h)
  | env, .cartesian es, h => congrArg cartSet (exprListNoVarPred_eval ops bad hag recFn env es h)
  | env, .fnSet a b, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1, exprNoVarPred_eval ops bad hag recFn env b h.2]
  | env, .recSet fs, h => congrArg Val.recSet (recSetPairsNoVarPred_eval ops bad hag recFn env fs h)
  | env, .card a, h => by simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h]
  | env, .len a, h => congrArg Val.len (exprNoVarPred_eval ops bad hag recFn env a h)
  | env, .head a, h => congrArg Val.head (exprNoVarPred_eval ops bad hag recFn env a h)
  | env, .tail a, h => congrArg Val.tail (exprNoVarPred_eval ops bad hag recFn env a h)
  | env, .append a b, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1, exprNoVarPred_eval ops bad hag recFn env b h.2]
  | env, .concat a b, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1, exprNoVarPred_eval ops bad hag recFn env b h.2]
  | env, .subseq a b k, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1.1,
      exprNoVarPred_eval ops bad hag recFn env b h.1.2, exprNoVarPred_eval ops bad hag recFn env k h.2]
  | env, .selectSeq a p, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1]
    congr 1; funext v
    exact propext (formNoVarPred_eval ops bad hag recFn (push env v) p h.2)
  | env, .foldSeq r od a b st, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1.1, exprNoVarPred_eval ops bad hag recFn env b h.1.2]
    congr 1; funext x acc
    exact exprNoVarPred_eval ops bad hag recFn (push (push env acc) x) st h.2
  | env, .foldSetAC op dm b el, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env dm h.1.1, exprNoVarPred_eval ops bad hag recFn env b h.1.2]
    congr 1; funext v
    exact exprNoVarPred_eval ops bad hag recFn (push env v) el h.2
  | env, .copiesIn a b, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1, exprNoVarPred_eval ops bad hag recFn env b h.2]
  | env, .bagCup a b, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1, exprNoVarPred_eval ops bad hag recFn env b h.2]
  | env, .bagDiff a b, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1, exprNoVarPred_eval ops bad hag recFn env b h.2]
  | env, .bagUnion a, h => congrArg (Val.bagUnion ops) (exprNoVarPred_eval ops bad hag recFn env a h)
  | env, .bagCard a, h => congrArg (Val.bagCard ops) (exprNoVarPred_eval ops bad hag recFn env a h)
  | env, .bagOfAll a b, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1]
    have hf : (fun v => evalExprRec ops s1 t1 recFn (push env v) b) =
        (fun v => evalExprRec ops s2 t2 recFn (push env v) b) := funext fun v =>
      exprNoVarPred_eval ops bad hag recFn (push env v) b h.2
    rw [hf]
  | env, .foldBag op a b, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env a h.1, exprNoVarPred_eval ops bad hag recFn env b h.2]
  | env, .ite cond y n, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    change @ite _ (evalFormRec ops s1 t1 recFn env cond) (Classical.propDecidable _)
        (evalExprRec ops s1 t1 recFn env y) (evalExprRec ops s1 t1 recFn env n) =
      @ite _ (evalFormRec ops s2 t2 recFn env cond) (Classical.propDecidable _)
        (evalExprRec ops s2 t2 recFn env y) (evalExprRec ops s2 t2 recFn env n)
    rw [propext (formNoVarPred_eval ops bad hag recFn env cond h.1.1),
      exprNoVarPred_eval ops bad hag recFn env y h.1.2, exprNoVarPred_eval ops bad hag recFn env n h.2]
  | env, .letBind v bd, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env v h.1]
    exact exprNoVarPred_eval ops bad hag recFn (push env (evalExprRec ops s2 t2 recFn env v)) bd h.2
  | env, .ofForm f, h => by
    change Val.atom (ops.boolAtom (@decide (evalFormRec ops s1 t1 recFn env f) (Classical.propDecidable _))) =
      Val.atom (ops.boolAtom (@decide (evalFormRec ops s2 t2 recFn env f) (Classical.propDecidable _)))
    rw [propext (formNoVarPred_eval ops bad hag recFn env f h)]
  | env, .atomOp _ es, h => by simp only [evalExprRec, exprListNoVarPred_eval ops bad hag recFn env es h]
  | env, .atomSetOp _ es, h => by simp only [evalExprRec, exprListNoVarPred_eval ops bad hag recFn env es h]
  | env, .atomSetAgg id a, h => by
    have ha := exprNoVarPred_eval ops bad hag recFn env a h
    change @ite _ (Val.allAtoms (evalExprRec ops s1 t1 recFn env a)) (Classical.propDecidable _)
        (Val.atom (ops.atomSetAgg id (fun a1 => Val.mem (Val.atom a1) (evalExprRec ops s1 t1 recFn env a)))) Val.err =
      @ite _ (Val.allAtoms (evalExprRec ops s2 t2 recFn env a)) (Classical.propDecidable _)
        (Val.atom (ops.atomSetAgg id (fun a1 => Val.mem (Val.atom a1) (evalExprRec ops s2 t2 recFn env a)))) Val.err
    rw [ha]
  | env, .atomChoose dm p, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    have hdm := exprNoVarPred_eval ops bad hag recFn env dm h.1
    change @ite _ (Val.allAtoms (evalExprRec ops s1 t1 recFn env dm)) (Classical.propDecidable _)
        (Val.atom (ops.chooseAtom (fun a => Val.mem (Val.atom a) (evalExprRec ops s1 t1 recFn env dm) ∧
          evalFormRec ops s1 t1 recFn (push env (Val.atom a)) p))) Val.err =
      @ite _ (Val.allAtoms (evalExprRec ops s2 t2 recFn env dm)) (Classical.propDecidable _)
        (Val.atom (ops.chooseAtom (fun a => Val.mem (Val.atom a) (evalExprRec ops s2 t2 recFn env dm) ∧
          evalFormRec ops s2 t2 recFn (push env (Val.atom a)) p))) Val.err
    rw [hdm]
    have hp : (fun a => Val.mem (Val.atom a) (evalExprRec ops s2 t2 recFn env dm) ∧
        evalFormRec ops s1 t1 recFn (push env (Val.atom a)) p) =
        (fun a => Val.mem (Val.atom a) (evalExprRec ops s2 t2 recFn env dm) ∧
        evalFormRec ops s2 t2 recFn (push env (Val.atom a)) p) := funext fun a =>
      congrArg (Val.mem (Val.atom a) _ ∧ ·) (propext (formNoVarPred_eval ops bad hag recFn (push env (Val.atom a)) p h.2))
    rw [hp]
  | env, .chooseKeyFree dm p, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    have hdm := exprNoVarPred_eval ops bad hag recFn env dm h.1
    change @ite _ (Val.allKeyFree (evalExprRec ops s1 t1 recFn env dm)) (Classical.propDecidable _)
        (liftKeyFree (ops.chooseKeyFree (fun r =>
          Val.mem (liftKeyFree r) (evalExprRec ops s1 t1 recFn env dm) ∧
            evalFormRec ops s1 t1 recFn (push env (liftKeyFree r)) p))) Val.err =
      @ite _ (Val.allKeyFree (evalExprRec ops s2 t2 recFn env dm)) (Classical.propDecidable _)
        (liftKeyFree (ops.chooseKeyFree (fun r =>
          Val.mem (liftKeyFree r) (evalExprRec ops s2 t2 recFn env dm) ∧
            evalFormRec ops s2 t2 recFn (push env (liftKeyFree r)) p))) Val.err
    rw [hdm]
    have hp : (fun r => Val.mem (liftKeyFree r) (evalExprRec ops s2 t2 recFn env dm) ∧
        evalFormRec ops s1 t1 recFn (push env (liftKeyFree r)) p) =
        (fun r => Val.mem (liftKeyFree r) (evalExprRec ops s2 t2 recFn env dm) ∧
        evalFormRec ops s2 t2 recFn (push env (liftKeyFree r)) p) := funext fun r =>
      congrArg (Val.mem (liftKeyFree r) _ ∧ ·) (propext (formNoVarPred_eval ops bad hag recFn (push env (liftKeyFree r)) p h.2))
    rw [hp]
  | env, .fixSet b i st, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env i h.1]
    have hst : (fun v => evalExprRec ops s1 t1 recFn (push env v) st) =
        (fun v => evalExprRec ops s2 t2 recFn (push env v) st) := funext fun v =>
      exprNoVarPred_eval ops bad hag recFn (push env v) st h.2
    rw [hst]
  | env, .iterRec fu i cond st bs, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env i h.1.1.1]
    have hc : (fun v => evalFormRec ops s1 t1 recFn (push env v) cond) =
        (fun v => evalFormRec ops s2 t2 recFn (push env v) cond) := funext fun v =>
      propext (formNoVarPred_eval ops bad hag recFn (push env v) cond h.1.1.2)
    have hst : (fun v => evalExprRec ops s1 t1 recFn (push env v) st) =
        (fun v => evalExprRec ops s2 t2 recFn (push env v) st) := funext fun v =>
      exprNoVarPred_eval ops bad hag recFn (push env v) st h.1.2
    have hbs : (fun v => evalExprRec ops s1 t1 recFn (push env v) bs) =
        (fun v => evalExprRec ops s2 t2 recFn (push env v) bs) := funext fun v =>
      exprNoVarPred_eval ops bad hag recFn (push env v) bs h.2
    rw [hc, hst, hbs]
  | env, .letRec fu i bd, h => by
    simp only [exprNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprRec, exprNoVarPred_eval ops bad hag recFn env i h.1]
    have hbd : (fun f v => evalExprRec ops s1 t1 f (push env v) bd) =
        (fun f v => evalExprRec ops s2 t2 f (push env v) bd) := funext fun f => funext fun v =>
      exprNoVarPred_eval ops bad hag f (push env v) bd h.2
    rw [hbd]
  | env, .recCall a, h => congrArg recFn (exprNoVarPred_eval ops bad hag recFn env a h)

theorem exprListNoVarPred_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (bad : V → Bool) {s1 t1 s2 t2 : State V sizes A}
    (hag : ∀ v, bad v = false → s1 v = s2 v ∧ t1 v = t2 v)
    (recFn : Val sizes A → Val sizes A) :
    ∀ (env : Env sizes A) (es : List (Expr d V)), exprListNoVarPred bad es = true →
      evalExprListRec ops s1 t1 recFn env es = evalExprListRec ops s2 t2 recFn env es
  | _, [], _ => rfl
  | env, a :: as, h => by
    simp only [exprListNoVarPred, Bool.and_eq_true] at h
    simp only [evalExprListRec, exprNoVarPred_eval ops bad hag recFn env a h.1,
      exprListNoVarPred_eval ops bad hag recFn env as h.2]

theorem recFieldsNoVarPred_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (bad : V → Bool) {s1 t1 s2 t2 : State V sizes A}
    (hag : ∀ v, bad v = false → s1 v = s2 v ∧ t1 v = t2 v)
    (recFn : Val sizes A → Val sizes A) :
    ∀ (env : Env sizes A) (fs : List (Nat × Expr d V)), recFieldsNoVarPred bad fs = true →
      evalRecPairsRec ops s1 t1 recFn env fs = evalRecPairsRec ops s2 t2 recFn env fs
  | _, [], _ => rfl
  | env, (_, a) :: fs, h => by
    simp only [recFieldsNoVarPred, Bool.and_eq_true] at h
    simp only [evalRecPairsRec, exprNoVarPred_eval ops bad hag recFn env a h.1,
      recFieldsNoVarPred_eval ops bad hag recFn env fs h.2]

theorem recSetPairsNoVarPred_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (bad : V → Bool) {s1 t1 s2 t2 : State V sizes A}
    (hag : ∀ v, bad v = false → s1 v = s2 v ∧ t1 v = t2 v)
    (recFn : Val sizes A → Val sizes A) :
    ∀ (env : Env sizes A) (fs : List (Nat × Expr d V)), recFieldsNoVarPred bad fs = true →
      evalRecSetPairsRec ops s1 t1 recFn env fs = evalRecSetPairsRec ops s2 t2 recFn env fs
  | _, [], _ => rfl
  | env, (_, a) :: fs, h => by
    simp only [recFieldsNoVarPred, Bool.and_eq_true] at h
    simp only [evalRecSetPairsRec, exprNoVarPred_eval ops bad hag recFn env a h.1,
      recSetPairsNoVarPred_eval ops bad hag recFn env fs h.2]

theorem formNoVarPred_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (bad : V → Bool) {s1 t1 s2 t2 : State V sizes A}
    (hag : ∀ v, bad v = false → s1 v = s2 v ∧ t1 v = t2 v)
    (recFn : Val sizes A → Val sizes A) :
    ∀ (env : Env sizes A) (f : Form d V), formNoVarPred bad f = true →
      (evalFormRec ops s1 t1 recFn env f ↔ evalFormRec ops s2 t2 recFn env f)
  | _, .truth _, _ => Iff.rfl
  | env, .ofExpr a, h => by simp only [evalFormRec, exprNoVarPred_eval ops bad hag recFn env a h]
  | env, .eq a b, h => by
    simp only [formNoVarPred, Bool.and_eq_true] at h
    simp only [evalFormRec, exprNoVarPred_eval ops bad hag recFn env a h.1, exprNoVarPred_eval ops bad hag recFn env b h.2]
  | env, .mem a sp, h => by
    simp only [formNoVarPred, Bool.and_eq_true] at h
    simp only [evalFormRec, exprNoVarPred_eval ops bad hag recFn env a h.1]
    exact setPredNoVarPred_eval ops bad hag recFn env sp h.2 _
  | env, .subsetEq a sp, h => by
    simp only [formNoVarPred, Bool.and_eq_true] at h
    simp only [evalFormRec, exprNoVarPred_eval ops bad hag recFn env a h.1]
    exact and_congr Iff.rfl (forall_congr' fun v => imp_congr Iff.rfl (setPredNoVarPred_eval ops bad hag recFn env sp h.2 v))
  | env, .isFiniteSet a, h => by simp only [evalFormRec, exprNoVarPred_eval ops bad hag recFn env a h]
  | env, .isABag a, h => by simp only [evalFormRec, exprNoVarPred_eval ops bad hag recFn env a h]
  | env, .bagIn a b, h => by
    simp only [formNoVarPred, Bool.and_eq_true] at h
    simp only [evalFormRec, exprNoVarPred_eval ops bad hag recFn env a h.1, exprNoVarPred_eval ops bad hag recFn env b h.2]
  | env, .sqSubseteq a b, h => by
    simp only [formNoVarPred, Bool.and_eq_true] at h
    simp only [evalFormRec, exprNoVarPred_eval ops bad hag recFn env a h.1, exprNoVarPred_eval ops bad hag recFn env b h.2]
  | env, .conj a b, h => by
    simp only [formNoVarPred, Bool.and_eq_true] at h
    exact and_congr (formNoVarPred_eval ops bad hag recFn env a h.1) (formNoVarPred_eval ops bad hag recFn env b h.2)
  | env, .disj a b, h => by
    simp only [formNoVarPred, Bool.and_eq_true] at h
    exact or_congr (formNoVarPred_eval ops bad hag recFn env a h.1) (formNoVarPred_eval ops bad hag recFn env b h.2)
  | env, .neg a, h => not_congr (formNoVarPred_eval ops bad hag recFn env a h)
  | env, .impl a b, h => by
    simp only [formNoVarPred, Bool.and_eq_true] at h
    exact imp_congr (formNoVarPred_eval ops bad hag recFn env a h.1) (formNoVarPred_eval ops bad hag recFn env b h.2)
  | env, .iff a b, h => by
    simp only [formNoVarPred, Bool.and_eq_true] at h
    exact iff_congr (formNoVarPred_eval ops bad hag recFn env a h.1) (formNoVarPred_eval ops bad hag recFn env b h.2)
  | env, .ite cond y n, h => by
    simp only [formNoVarPred, Bool.and_eq_true] at h
    exact or_congr (and_congr (formNoVarPred_eval ops bad hag recFn env cond h.1.1) (formNoVarPred_eval ops bad hag recFn env y h.1.2))
      (and_congr (not_congr (formNoVarPred_eval ops bad hag recFn env cond h.1.1)) (formNoVarPred_eval ops bad hag recFn env n h.2))
  | env, .letBind v bd, h => by
    simp only [formNoVarPred, Bool.and_eq_true] at h
    simp only [evalFormRec, exprNoVarPred_eval ops bad hag recFn env v h.1]
    exact formNoVarPred_eval ops bad hag recFn (push env (evalExprRec ops s2 t2 recFn env v)) bd h.2
  | env, .all dm bd, h => by
    simp only [formNoVarPred, Bool.and_eq_true] at h
    exact forall_congr' fun v => imp_congr (setPredNoVarPred_eval ops bad hag recFn env dm h.1 v)
      (formNoVarPred_eval ops bad hag recFn (push env v) bd h.2)
  | env, .some dm bd, h => by
    simp only [formNoVarPred, Bool.and_eq_true] at h
    exact exists_congr fun v => and_congr (setPredNoVarPred_eval ops bad hag recFn env dm h.1 v)
      (formNoVarPred_eval ops bad hag recFn (push env v) bd h.2)
  | env, .atomRel _ es, h => by simp only [evalFormRec, exprListNoVarPred_eval ops bad hag recFn env es h]

theorem setPredNoVarPred_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (bad : V → Bool) {s1 t1 s2 t2 : State V sizes A}
    (hag : ∀ v, bad v = false → s1 v = s2 v ∧ t1 v = t2 v)
    (recFn : Val sizes A → Val sizes A) :
    ∀ (env : Env sizes A) (sp : SetPred d V), setPredNoVarPred bad sp = true →
      ∀ v : Val sizes A, evalSetPredRec ops s1 t1 recFn env sp v ↔ evalSetPredRec ops s2 t2 recFn env sp v
  | env, .expr a, h, _ => by simp only [evalSetPredRec, exprNoVarPred_eval ops bad hag recFn env a h]
  | _, .atomPred _, _, _ => Iff.rfl
  | _, .group _, _, _ => Iff.rfl
  | env, .enum es, h, _ => by simp only [evalSetPredRec, exprListNoVarPred_eval ops bad hag recFn env es h]
  | env, .cup a b, h, v => by
    simp only [setPredNoVarPred, Bool.and_eq_true] at h
    exact or_congr (setPredNoVarPred_eval ops bad hag recFn env a h.1 v) (setPredNoVarPred_eval ops bad hag recFn env b h.2 v)
  | env, .cap a b, h, v => by
    simp only [setPredNoVarPred, Bool.and_eq_true] at h
    exact and_congr (setPredNoVarPred_eval ops bad hag recFn env a h.1 v) (setPredNoVarPred_eval ops bad hag recFn env b h.2 v)
  | env, .diff a b, h, v => by
    simp only [setPredNoVarPred, Bool.and_eq_true] at h
    exact and_congr (setPredNoVarPred_eval ops bad hag recFn env a h.1 v) (not_congr (setPredNoVarPred_eval ops bad hag recFn env b h.2 v))
  | env, .subset p, h, v =>
    and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl (setPredNoVarPred_eval ops bad hag recFn env p h x))
  | env, .seq p, h, v => by
    simp only [evalSetPredRec]
    cases Val.seqElems v with
    | none => exact Iff.rfl
    | some xs => exact forall_congr' fun x => imp_congr Iff.rfl (setPredNoVarPred_eval ops bad hag recFn env p h x)
  | env, .times ps, h, v => by
    simp only [evalSetPredRec]
    cases Val.seqElems v with
    | none => exact Iff.rfl
    | some xs => exact setPredListNoVarPred_eval ops bad hag recFn env ps h xs
  | env, .fnSet a b, h, v => by
    simp only [setPredNoVarPred, Bool.and_eq_true] at h
    exact and_congr Iff.rfl (and_congr
      (forall_congr' fun k => iff_congr Iff.rfl (setPredNoVarPred_eval ops bad hag recFn env a h.1 k))
      (forall_congr' fun k => forall_congr' fun w => imp_congr Iff.rfl (setPredNoVarPred_eval ops bad hag recFn env b h.2 w)))
  | env, .recSet fs, h, v =>
    and_congr Iff.rfl (and_congr Iff.rfl (recSetFieldsNoVarPred_eval ops bad hag recFn env fs h v))
  | env, .filter dm p, h, v => by
    simp only [setPredNoVarPred, Bool.and_eq_true] at h
    exact and_congr (setPredNoVarPred_eval ops bad hag recFn env dm h.1 v)
      (formNoVarPred_eval ops bad hag recFn (push env v) p h.2)

theorem setPredListNoVarPred_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (bad : V → Bool) {s1 t1 s2 t2 : State V sizes A}
    (hag : ∀ v, bad v = false → s1 v = s2 v ∧ t1 v = t2 v)
    (recFn : Val sizes A → Val sizes A) :
    ∀ (env : Env sizes A) (ps : List (SetPred d V)), setPredListNoVarPred bad ps = true →
      ∀ xs : List (Val sizes A), evalSetPredListRec ops s1 t1 recFn env ps xs ↔ evalSetPredListRec ops s2 t2 recFn env ps xs
  | _, [], _, [] => Iff.rfl
  | env, p :: ps, h, x :: xs => by
    simp only [setPredListNoVarPred, Bool.and_eq_true] at h
    exact and_congr (setPredNoVarPred_eval ops bad hag recFn env p h.1 x)
      (setPredListNoVarPred_eval ops bad hag recFn env ps h.2 xs)
  | _, [], _, _ :: _ => Iff.rfl
  | _, _ :: _, _, [] => Iff.rfl

theorem recSetFieldsNoVarPred_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (bad : V → Bool) {s1 t1 s2 t2 : State V sizes A}
    (hag : ∀ v, bad v = false → s1 v = s2 v ∧ t1 v = t2 v)
    (recFn : Val sizes A → Val sizes A) :
    ∀ (env : Env sizes A) (fs : List (Nat × SetPred d V)), recSetFieldsNoVarPred bad fs = true →
      ∀ v : Val sizes A, evalRecSetPredsRec ops s1 t1 recFn env fs v ↔ evalRecSetPredsRec ops s2 t2 recFn env fs v
  | _, [], _, _ => Iff.rfl
  | env, (_, sp) :: fs, h, v => by
    simp only [recSetFieldsNoVarPred, Bool.and_eq_true] at h
    exact and_congr Iff.rfl (and_congr
      (forall_congr' fun w => imp_congr Iff.rfl (setPredNoVarPred_eval ops bad hag recFn env sp h.1 w))
      (recSetFieldsNoVarPred_eval ops bad hag recFn env fs h.2 v))
end

theorem Val.isSet_groupSet {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (mask : GroupMask d) : Val.isSet (Val.groupSet (sizes := sizes) (A := A) mask) := trivial

theorem Val.mem_groupSet_iff {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (mask : GroupMask d) (x : Val sizes A) :
    Val.mem x (Val.groupSet (sizes := sizes) (A := A) mask) ↔
      ∃ k : Key sizes, mask k.1 = true ∧ x = Val.key k := by
  simp only [Val.groupSet, Val.mem_set_iff]
  constructor
  · intro hx
    rcases List.mem_flatMap.mp hx with ⟨g, _hgmem, hg⟩
    by_cases hm : mask g = true
    · simp only [hm, ↓reduceIte, List.mem_map] at hg
      rcases hg with ⟨i, _, hix⟩
      exact ⟨⟨g, i⟩, hm, hix.symm⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hg
  · rintro ⟨⟨g, i⟩, hm, rfl⟩
    refine List.mem_flatMap.mpr ⟨g, List.mem_finRange g, ?_⟩
    simp only [hm, ↓reduceIte, List.mem_map]
    exact ⟨i, List.mem_finRange i, rfl⟩

theorem isSortOrEmptySetPred_mem {d cLen : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State (ExtVar V cLen) sizes A) (env : Env sizes A)
    {gAlloc : Fin d} {emptyKey : Nat} {sp : SetPred d (ExtVar V cLen)}
    (hsp : isSortOrEmptySetPred gAlloc emptyKey sp = true) {x : Val sizes A}
    (hx : x = Val.atom (ops.atomVal emptyKey) ∨ ∃ k : Fin (sizes gAlloc), x = Val.key ⟨gAlloc, k⟩) :
    evalSetPred ops s t env sp x := by
  have hmem_key : ∀ k : Fin (sizes gAlloc), Val.mem (Val.key (A := A) ⟨gAlloc, k⟩) (Val.groupSet (singleMask gAlloc)) := by
    intro k
    exact (Val.mem_groupSet_iff (singleMask gAlloc) _).mpr ⟨⟨gAlloc, k⟩, by simp [singleMask], rfl⟩
  cases sp with
  | cup a b =>
    cases a with
    | group m =>
      cases b with
      | enum es =>
        cases es with
        | nil => simp [isSortOrEmptySetPred] at hsp
        | cons e rest =>
          cases e with
          | atom a0 =>
            cases rest with
            | nil =>
              simp only [isSortOrEmptySetPred, Bool.and_eq_true, beq_iff_eq] at hsp
              have hm := maskEqb_sound hsp.1
              subst hm; rcases hsp with ⟨_, rfl⟩
              rcases hx with rfl | ⟨k, rfl⟩
              · right; simp [evalSetPred, evalSetPredRec, evalExprListRec, evalExprRec]
              · left; exact hmem_key k
            | cons _ _ => simp [isSortOrEmptySetPred] at hsp
          | _ => simp [isSortOrEmptySetPred] at hsp
      | _ => simp [isSortOrEmptySetPred] at hsp
    | enum es =>
      cases es with
      | nil => simp [isSortOrEmptySetPred] at hsp
      | cons e rest =>
        cases e with
        | atom a0 =>
          cases rest with
          | nil =>
            cases b with
            | group m =>
              simp only [isSortOrEmptySetPred, Bool.and_eq_true, beq_iff_eq] at hsp
              have hm := maskEqb_sound hsp.1
              subst hm; rcases hsp with ⟨_, rfl⟩
              rcases hx with rfl | ⟨k, rfl⟩
              · left; simp [evalSetPred, evalSetPredRec, evalExprListRec, evalExprRec]
              · right; exact hmem_key k
            | _ => simp [isSortOrEmptySetPred] at hsp
          | cons _ _ => simp [isSortOrEmptySetPred] at hsp
        | _ => simp [isSortOrEmptySetPred] at hsp
    | _ => simp [isSortOrEmptySetPred] at hsp
  | expr e =>
    cases e with
    | cup a b =>
      cases a with
      | groupSet m =>
        cases b with
        | setEnum es =>
          cases es with
          | nil => simp [isSortOrEmptySetPred] at hsp
          | cons e0 rest =>
            cases e0 with
            | atom a0 =>
              cases rest with
              | nil =>
                simp only [isSortOrEmptySetPred, Bool.and_eq_true, beq_iff_eq] at hsp
                have hm := maskEqb_sound hsp.1
                subst hm; rcases hsp with ⟨_, rfl⟩
                simp only [evalSetPred, evalSetPredRec, evalExprRec]
                rw [Val.mem_cup_iff (Val.isSet_groupSet _) (Val.isSet_set _) x]
                rcases hx with rfl | ⟨k, rfl⟩
                · right; simp [Val.mem_set_iff, evalExprListRec, evalExprRec]
                · left; exact hmem_key k
              | cons _ _ => simp [isSortOrEmptySetPred] at hsp
            | _ => simp [isSortOrEmptySetPred] at hsp
        | _ => simp [isSortOrEmptySetPred] at hsp
      | setEnum es =>
        cases es with
        | nil => simp [isSortOrEmptySetPred] at hsp
        | cons e0 rest =>
          cases e0 with
          | atom a0 =>
            cases rest with
            | nil =>
              cases b with
              | groupSet m =>
                simp only [isSortOrEmptySetPred, Bool.and_eq_true, beq_iff_eq] at hsp
                have hm := maskEqb_sound hsp.1
                subst hm; rcases hsp with ⟨_, rfl⟩
                simp only [evalSetPred, evalSetPredRec, evalExprRec]
                rw [Val.mem_cup_iff (Val.isSet_set _) (Val.isSet_groupSet _) x]
                rcases hx with rfl | ⟨k, rfl⟩
                · left; simp [Val.mem_set_iff, evalExprListRec, evalExprRec]
                · right; exact hmem_key k
              | _ => simp [isSortOrEmptySetPred] at hsp
            | cons _ _ => simp [isSortOrEmptySetPred] at hsp
          | _ => simp [isSortOrEmptySetPred] at hsp
      | _ => simp [isSortOrEmptySetPred] at hsp
    | _ => simp [isSortOrEmptySetPred] at hsp
  | _ => simp [isSortOrEmptySetPred] at hsp

def exprIsAtom {d : Nat} {V : Type} : Expr d V → Bool
  | .atom _ => true
  | _ => false

private theorem exprIsAtom_true {d : Nat} {V : Type} {e : Expr d V}
    (h : exprIsAtom e = true) : ∃ k, e = Expr.atom k := by
  cases e with
  | atom k => exact ⟨k, rfl⟩
  | _ => simp [exprIsAtom] at h

private theorem exprIsAtom_false {d : Nat} {V : Type} {e : Expr d V}
    (h : exprIsAtom e = false) : ∀ k, e ≠ Expr.atom k := by
  intro k heq
  subst heq
  simp [exprIsAtom] at h

private theorem isLastVarExpr_spec {d cLen : Nat} {V : Type} [DecidableEq V]
    (lv : V) {a : Expr d (ExtVar V cLen)} (h : isLastVarExpr lv a = true) :
    ∃ v : V, a = Expr.var (.inl v) ∧ (v == lv) = true := by
  cases a with
  | var ev =>
    cases ev with
    | inl v => simp only [isLastVarExpr] at h; exact ⟨v, rfl, h⟩
    | inr _ => simp [isLastVarExpr] at h
  | _ => simp [isLastVarExpr] at h

private theorem lastBad_hbad {d cLen : Nat} {sizes : Fin d → Nat} {V A : Type}
    [DecidableEq V] [HasNatAtom A]
    (lv : V) {s1 t1 s2 t2 : State (ExtVar V cLen) sizes A}
    (hag : ∀ ev, ev ≠ .inl lv → s1 ev = s2 ev ∧ t1 ev = t2 ev) :
    ∀ ev, (match ev with | .inl v => v == lv | .inr _ => false) = false →
      s1 ev = s2 ev ∧ t1 ev = t2 ev := by
  intro ev h
  apply hag
  intro heq
  subst heq
  simp at h

set_option maxHeartbeats 1000000 in
theorem formLastIndiff_eval {d cLen : Nat} {sizes : Fin d → Nat} {V A : Type} [DecidableEq V] [HasNatAtom A]
    (ops : AtomOps A) (lv : V) (gAlloc : Fin d) (emptyKey : Nat)
    {s1 t1 s2 t2 : State (ExtVar V cLen) sizes A}
    (hag : ∀ ev, ev ≠ .inl lv → s1 ev = s2 ev ∧ t1 ev = t2 ev)
    (hemp : s1 (.inl lv) = Val.atom (ops.atomVal emptyKey) ↔ s2 (.inl lv) = Val.atom (ops.atomVal emptyKey))
    (hd1 : s1 (.inl lv) = Val.atom (ops.atomVal emptyKey) ∨ ∃ k : Fin (sizes gAlloc), s1 (.inl lv) = Val.key ⟨gAlloc, k⟩)
    (hd2 : s2 (.inl lv) = Val.atom (ops.atomVal emptyKey) ∨ ∃ k : Fin (sizes gAlloc), s2 (.inl lv) = Val.key ⟨gAlloc, k⟩) :
    ∀ (env : Env sizes A) (f : Form d (ExtVar V cLen)),
      formLastIndiff lv gAlloc emptyKey f = true →
      (evalForm ops s1 t1 env f ↔ evalForm ops s2 t2 env f)
  | env, .eq a b, hf => by
    by_cases hb : exprIsAtom b = true
    · rcases exprIsAtom_true hb with ⟨k, rfl⟩
      rw [formLastIndiff.eq_1 lv gAlloc emptyKey a k] at hf
      by_cases hc : (isLastVarExpr lv a && (k == emptyKey)) = true
      · simp only [hc, ↓reduceIte] at hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hlv, rfl⟩ := hc
        obtain ⟨v, rfl, hv⟩ := isLastVarExpr_spec lv hlv
        have hveq : v = lv := beq_iff_eq.mp hv
        rw [hveq]
        exact hemp
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hf
        simp only [evalForm, evalFormRec]
        rw [exprNoVarPred_eval ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
          (lastBad_hbad lv hag) (fun _ => Val.err) env a hf]
        simp only [evalExprRec]
    · have hbf : exprIsAtom b = false := by cases h : exprIsAtom b <;> simp_all
      have hbnot : ∀ k, b ≠ Expr.atom k := exprIsAtom_false hbf
      by_cases ha : exprIsAtom a = true
      · rcases exprIsAtom_true ha with ⟨k, rfl⟩
        rw [formLastIndiff.eq_2 lv gAlloc emptyKey k b hbnot] at hf
        by_cases hc : (isLastVarExpr lv b && (k == emptyKey)) = true
        · simp only [hc, ↓reduceIte] at hf
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨hlv, rfl⟩ := hc
          obtain ⟨v, rfl, hv⟩ := isLastVarExpr_spec lv hlv
          have hveq : v = lv := beq_iff_eq.mp hv
          rw [hveq]
          exact ⟨fun h => (hemp.mp h.symm).symm, fun h => (hemp.mpr h.symm).symm⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hf
          simp only [evalForm, evalFormRec]
          rw [exprNoVarPred_eval ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
            (lastBad_hbad lv hag) (fun _ => Val.err) env b hf]
          simp only [evalExprRec]
      · have haf : exprIsAtom a = false := by cases h : exprIsAtom a <;> simp_all
        have hanot : ∀ k, a ≠ Expr.atom k := exprIsAtom_false haf
        have hf13 : formLastIndiff lv gAlloc emptyKey (.eq a b) =
            formNoVarPred (fun ev => match ev with | .inl v => v == lv | .inr _ => false) (.eq a b) := by
          apply formLastIndiff.eq_13
          · intro _ k h; injection h with _ h'; exact hbnot k h'
          · intro k _ h; injection h with h' _; exact hanot k h'
          all_goals (intros; simp_all)
        rw [hf13] at hf
        exact formNoVarPred_eval ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
          (lastBad_hbad lv hag) _ env _ hf
  | env, .mem a sp, hf => by
    unfold formLastIndiff at hf
    by_cases hc : (isLastVarExpr lv a && isSortOrEmptySetPred gAlloc emptyKey sp) = true
    · simp only [Bool.and_eq_true] at hc
      rcases hc with ⟨hlv, hsp⟩
      cases a with
      | var ev =>
        cases ev with
        | inl v =>
          simp only [isLastVarExpr, beq_iff_eq] at hlv
          subst hlv
          exact ⟨fun _ => isSortOrEmptySetPred_mem ops s2 t2 env hsp hd2,
                 fun _ => isSortOrEmptySetPred_mem ops s1 t1 env hsp hd1⟩
        | inr _ => simp [isLastVarExpr] at hlv
      | _ => simp [isLastVarExpr] at hlv
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hf
      simp only [evalForm, evalFormRec, evalExprRec,
        exprNoVarPred_eval ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
          (lastBad_hbad lv hag) _ env a hf.1]
      exact setPredNoVarPred_eval ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
        (lastBad_hbad lv hag) _ env sp hf.2 _
  | env, .conj a b, hf => by
    simp only [formLastIndiff, Bool.and_eq_true] at hf
    exact and_congr (formLastIndiff_eval ops lv gAlloc emptyKey hag hemp hd1 hd2 env a hf.1)
      (formLastIndiff_eval ops lv gAlloc emptyKey hag hemp hd1 hd2 env b hf.2)
  | env, .disj a b, hf => by
    simp only [formLastIndiff, Bool.and_eq_true] at hf
    exact or_congr (formLastIndiff_eval ops lv gAlloc emptyKey hag hemp hd1 hd2 env a hf.1)
      (formLastIndiff_eval ops lv gAlloc emptyKey hag hemp hd1 hd2 env b hf.2)
  | env, .neg a, hf =>
    not_congr (formLastIndiff_eval ops lv gAlloc emptyKey hag hemp hd1 hd2 env a hf)
  | env, .impl a b, hf => by
    simp only [formLastIndiff, Bool.and_eq_true] at hf
    exact imp_congr (formLastIndiff_eval ops lv gAlloc emptyKey hag hemp hd1 hd2 env a hf.1)
      (formLastIndiff_eval ops lv gAlloc emptyKey hag hemp hd1 hd2 env b hf.2)
  | env, .iff a b, hf => by
    simp only [formLastIndiff, Bool.and_eq_true] at hf
    exact iff_congr (formLastIndiff_eval ops lv gAlloc emptyKey hag hemp hd1 hd2 env a hf.1)
      (formLastIndiff_eval ops lv gAlloc emptyKey hag hemp hd1 hd2 env b hf.2)
  | env, .ite c y n, hf => by
    simp only [formLastIndiff, Bool.and_eq_true] at hf
    exact or_congr
      (and_congr (formLastIndiff_eval ops lv gAlloc emptyKey hag hemp hd1 hd2 env c hf.1.1)
        (formLastIndiff_eval ops lv gAlloc emptyKey hag hemp hd1 hd2 env y hf.1.2))
      (and_congr (not_congr (formLastIndiff_eval ops lv gAlloc emptyKey hag hemp hd1 hd2 env c hf.1.1))
        (formLastIndiff_eval ops lv gAlloc emptyKey hag hemp hd1 hd2 env n hf.2))
  | env, .letBind v bd, hf => by
    simp only [formLastIndiff, Bool.and_eq_true] at hf
    simp only [evalForm, evalFormRec, evalExprRec,
      exprNoVarPred_eval ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
        (lastBad_hbad lv hag) _ env v hf.1]
    exact formLastIndiff_eval ops lv gAlloc emptyKey hag hemp hd1 hd2
      (push env (evalExprRec ops s2 t2 (fun _ => Val.err) env v)) bd hf.2
  | env, .all dm bd, hf => by
    simp only [formLastIndiff, Bool.and_eq_true] at hf
    exact forall_congr' fun v => imp_congr
      (setPredNoVarPred_eval ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
        (lastBad_hbad lv hag) _ env dm hf.1 v)
      (formLastIndiff_eval ops lv gAlloc emptyKey hag hemp hd1 hd2 (push env v) bd hf.2)
  | env, .some dm bd, hf => by
    simp only [formLastIndiff, Bool.and_eq_true] at hf
    exact exists_congr fun v => and_congr
      (setPredNoVarPred_eval ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
        (lastBad_hbad lv hag) _ env dm hf.1 v)
      (formLastIndiff_eval ops lv gAlloc emptyKey hag hemp hd1 hd2 (push env v) bd hf.2)
  | env, .truth _, hf => by
    simp only [formLastIndiff] at hf
    exact formNoVarPred_eval ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
      (lastBad_hbad lv hag) _ env _ hf
  | env, .ofExpr _, hf => by
    simp only [formLastIndiff] at hf
    exact formNoVarPred_eval ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
      (lastBad_hbad lv hag) _ env _ hf
  | env, .subsetEq _ _, hf => by
    simp only [formLastIndiff] at hf
    exact formNoVarPred_eval ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
      (lastBad_hbad lv hag) _ env _ hf
  | env, .isFiniteSet _, hf => by
    simp only [formLastIndiff] at hf
    exact formNoVarPred_eval ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
      (lastBad_hbad lv hag) _ env _ hf
  | env, .isABag _, hf => by
    simp only [formLastIndiff] at hf
    exact formNoVarPred_eval ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
      (lastBad_hbad lv hag) _ env _ hf
  | env, .bagIn _ _, hf => by
    simp only [formLastIndiff] at hf
    exact formNoVarPred_eval ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
      (lastBad_hbad lv hag) _ env _ hf
  | env, .sqSubseteq _ _, hf => by
    simp only [formLastIndiff] at hf
    exact formNoVarPred_eval ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
      (lastBad_hbad lv hag) _ env _ hf
  | env, .atomRel _ _, hf => by
    simp only [formLastIndiff] at hf
    exact formNoVarPred_eval ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
      (lastBad_hbad lv hag) _ env _ hf

theorem Val.mem_cup_or {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (x a b : Val sizes A) (h : Val.mem x (Val.cup a b)) :
    Val.mem x a ∨ Val.mem x b := by
  induction a using Quotient.ind with
  | _ ar =>
    induction b using Quotient.ind with
    | _ br =>
      cases ar with
      | set xs =>
        cases br with
        | set ys =>
          have hxs : Val.isSet (Quotient.mk (valSetoid (Key sizes) A) (RawVal.set xs)) := trivial
          have hys : Val.isSet (Quotient.mk (valSetoid (Key sizes) A) (RawVal.set ys)) := trivial
          exact (Val.mem_cup_iff hxs hys x).mp h
        | _ => exact False.elim h
      | _ => exact False.elim h

theorem exprElemsFreeOfSort_swapPerm {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A)
    (g0 : Fin d) (a b : Fin (sizes g0)) :
    ∀ (e : Expr d V), exprElemsFreeOfSort g0 e = true →
      ∀ x : Val sizes A, Val.mem x (evalExpr ops s t env e) → renameVal (swapPerm g0 a b) x = x
  | .groupSet m, h, x, hx => by
    simp only [exprElemsFreeOfSort, Bool.not_eq_true'] at h
    rcases (Val.mem_groupSet_iff m x).mp hx with ⟨⟨g, i⟩, hmg, rfl⟩
    have hne : g ≠ g0 := fun heq => by subst heq; simp [h] at hmg
    rw [Val.rename_key, swapPerm_toFun_other_sort g0 a b hne i]
  | .setEnum es, h, x, hx => by
    simp only [exprElemsFreeOfSort, List.all_eq_true] at h
    have hmem : x ∈ evalExprListRec ops s t (fun _ => Val.err) env es := (Val.mem_set_iff _ _).mp hx
    clear hx
    induction es with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hhd := h hd (List.mem_cons_self ..)
        cases hd with
        | atom _ => rfl
        | _ => cases hhd
      · exact ih (fun e he => h e (List.mem_cons_of_mem _ he)) htl
  | .cup e1 e2, h, x, hx => by
    simp only [exprElemsFreeOfSort, Bool.and_eq_true] at h
    simp only [evalExpr, evalExprRec] at hx
    have hmem := Val.mem_cup_or x (evalExprRec ops s t (fun _ => Val.err) env e1)
      (evalExprRec ops s t (fun _ => Val.err) env e2) hx
    rcases hmem with h1 | h2
    · exact exprElemsFreeOfSort_swapPerm ops s t env g0 a b e1 h.1 x h1
    · exact exprElemsFreeOfSort_swapPerm ops s t env g0 a b e2 h.2 x h2
  | .atomSetOp id args, _, x, hx => by
    simp only [evalExpr, evalExprRec] at hx
    cases hc : collectAtoms (evalExprListRec ops s t (fun _ => Val.err) env args) with
    | none => rw [hc] at hx; cases hx
    | some as =>
      rw [hc] at hx
      rcases List.mem_map.mp ((Val.mem_set_iff _ _).mp hx) with ⟨a0, _, rfl⟩
      rfl
  | .err, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .atom _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .var _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .primeVar _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .localVar _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .seqLit _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .recLit _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .colonGt _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .atAt _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .fnApp _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .domain _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .except _ _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .fnConstruct _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .setFilter _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .setMap _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .cap _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .setMinus _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .union _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .powerset _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .cartesian _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .fnSet _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .recSet _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .card _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .len _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .head _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .tail _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .append _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .concat _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .subseq _ _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .selectSeq _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .foldSeq _ _ _ _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .foldSetAC _ _ _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .copiesIn _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .bagCup _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .bagDiff _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .bagUnion _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .bagCard _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .bagOfAll _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .foldBag _ _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .ite _ _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .letBind _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .ofForm _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .atomOp _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .atomSetAgg _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .atomChoose _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .chooseKeyFree _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .fixSet _ _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .iterRec _ _ _ _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .letRec _ _ _, h, _, _ => by simp [exprElemsFreeOfSort] at h
  | .recCall _, h, _, _ => by simp [exprElemsFreeOfSort] at h

theorem setPredFreeOfSort_swapPerm {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A)
    (g0 : Fin d) (a b : Fin (sizes g0)) :
    ∀ (sp : SetPred d V), setPredFreeOfSort g0 sp = true →
      ∀ x : Val sizes A, evalSetPred ops s t env sp x → renameVal (swapPerm g0 a b) x = x
  | .group m, h, x, hx => by
    simp only [setPredFreeOfSort, Bool.not_eq_true'] at h
    rcases (Val.mem_groupSet_iff m x).mp hx with ⟨⟨g, i⟩, hmg, rfl⟩
    have hne : g ≠ g0 := fun heq => by subst heq; simp [h] at hmg
    rw [Val.rename_key, swapPerm_toFun_other_sort g0 a b hne i]
  | .atomPred _, _, x, hx => by
    simp only [evalSetPred, evalSetPredRec] at hx
    induction x using Quotient.ind with
    | _ r => cases r <;> first | rfl | cases hx
  | .enum es, h, x, hx => by
    simp only [setPredFreeOfSort, List.all_eq_true] at h
    simp only [evalSetPred, evalSetPredRec] at hx
    induction es with
    | nil => cases hx
    | cons hd tl ih =>
      rcases List.mem_cons.mp hx with rfl | htl
      · have hhd := h hd (List.mem_cons_self ..)
        cases hd with
        | atom _ => rfl
        | _ => cases hhd
      · exact ih htl (fun e he => h e (List.mem_cons_of_mem _ he))
  | .expr e, h, x, hx => exprElemsFreeOfSort_swapPerm ops s t env g0 a b e h x hx
  | .cup p1 p2, h, x, hx => by
    simp only [setPredFreeOfSort, Bool.and_eq_true] at h
    rcases hx with h1 | h2
    · exact setPredFreeOfSort_swapPerm ops s t env g0 a b p1 h.1 x h1
    · exact setPredFreeOfSort_swapPerm ops s t env g0 a b p2 h.2 x h2
  | .cap p1 _, h, x, hx => setPredFreeOfSort_swapPerm ops s t env g0 a b p1 h x hx.1
  | .diff p1 _, h, x, hx => setPredFreeOfSort_swapPerm ops s t env g0 a b p1 h x hx.1
  | .filter dm _, h, x, hx => setPredFreeOfSort_swapPerm ops s t env g0 a b dm h x hx.1
  | .subset _, h, _, _ => by simp [setPredFreeOfSort] at h
  | .seq _, h, _, _ => by simp [setPredFreeOfSort] at h
  | .times _, h, _, _ => by simp [setPredFreeOfSort] at h
  | .fnSet _ _, h, _, _ => by simp [setPredFreeOfSort] at h
  | .recSet _, h, _, _ => by simp [setPredFreeOfSort] at h

theorem cartCons_ne_atom {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (s r : Val sizes A) (a : A) : cartCons s r ≠ Val.atom a := by
  induction s using Quotient.ind with
  | _ sr =>
    induction r using Quotient.ind with
    | _ rr =>
      cases sr <;> cases rr <;> simp only [cartCons] <;>
        first | exact Val.err_ne_atom a | exact Val.set_ne_atom _ a

theorem cartSet_ne_atom {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ss : List (Val sizes A)) (a : A) : cartSet ss ≠ Val.atom a := by
  induction ss with
  | nil => exact Val.set_ne_atom _ a
  | cons s rest _ => exact cartCons_ne_atom s (cartSet rest) a

theorem recCons_ne_atom {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (f : A) (s r : Val sizes A) (a : A) : recCons f s r ≠ Val.atom a := by
  induction s using Quotient.ind with
  | _ sr =>
    induction r using Quotient.ind with
    | _ rr =>
      cases sr <;> cases rr <;> simp only [recCons] <;>
        first | exact Val.err_ne_atom a | exact Val.set_ne_atom _ a

theorem recSet_ne_atom {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (fs : List (A × Val sizes A)) (a : A) : Val.recSet fs ≠ Val.atom a := by
  induction fs with
  | nil => exact Val.set_ne_atom _ a
  | cons hd rest _ => exact recCons_ne_atom hd.1 hd.2 (Val.recSet rest) a

theorem isNonAtomExpr_sound {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A)
    {e : Expr d V} (h : isNonAtomExpr e = true) (a : A) :
    evalExpr ops s t env e ≠ Val.atom a := by
  cases e with
  | seqLit _ => exact Val.seq_ne_atom _ a
  | setEnum _ => exact Val.set_ne_atom _ a
  | recLit _ => exact Val.fn_ne_atom _ a
  | colonGt _ _ => exact Val.fn_ne_atom _ a
  | groupSet _ => exact Val.set_ne_atom _ a
  | atAt f g =>
    simp only [evalExpr, evalExprRec]
    unfold Val.merge
    induction (evalExprRec ops s t (fun _ => Val.err) env f) using Quotient.ind with
    | _ rf =>
      induction (evalExprRec ops s t (fun _ => Val.err) env g) using Quotient.ind with
      | _ rg =>
        cases rf <;> cases rg <;> first | exact Val.err_ne_atom a | exact Val.fn_ne_atom _ a
  | fnConstruct dm bd =>
    simp only [evalExpr, evalExprRec]
    unfold Val.fnConstruct
    induction (evalExprRec ops s t (fun _ => Val.err) env dm) using Quotient.ind with
    | _ r => cases r <;> first | exact Val.err_ne_atom a | exact Val.fn_ne_atom _ a
  | fnSet dm rn =>
    simp only [evalExpr, evalExprRec]
    unfold Val.fnSet
    induction (evalExprRec ops s t (fun _ => Val.err) env dm) using Quotient.ind with
    | _ r1 =>
      induction (evalExprRec ops s t (fun _ => Val.err) env rn) using Quotient.ind with
      | _ r2 => cases r1 <;> cases r2 <;> first | exact Val.err_ne_atom a | exact Val.set_ne_atom _ a
  | recSet fs =>
    simp only [evalExpr, evalExprRec]
    exact recSet_ne_atom _ a
  | powerset x =>
    simp only [evalExpr, evalExprRec]
    unfold Val.powerset
    induction (evalExprRec ops s t (fun _ => Val.err) env x) using Quotient.ind with
    | _ r => cases r <;> first | exact Val.err_ne_atom a | exact Val.set_ne_atom _ a
  | cartesian es =>
    simp only [evalExpr, evalExprRec]
    exact cartSet_ne_atom _ a
  | _ => simp [isNonAtomExpr] at h

private theorem fieldsNodup_lookup_eq {d : Nat} {V : Type} :
    ∀ (fs : List (Nat × Expr d V)) {f : Nat} {e1 e2 : Expr d V},
      fieldsNodup fs = true → (f, e1) ∈ fs → (f, e2) ∈ fs → e1 = e2 := by
  intro fs
  induction fs with
  | nil => intro f e1 e2 _ h1 _; cases h1
  | cons hd tl ih =>
    intro f e1 e2 hnd h1 h2
    rcases hd with ⟨k, e0⟩
    simp only [fieldsNodup, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hnd
    rcases List.mem_cons.mp h1 with h1 | h1 <;> rcases List.mem_cons.mp h2 with h2 | h2
    · simp only [Prod.mk.injEq] at h1 h2; rw [h1.2, h2.2]
    · simp only [Prod.mk.injEq] at h1
      exact absurd h1.1 (hnd.1 (f, e2) h2)
    · simp only [Prod.mk.injEq] at h2
      exact absurd h2.1 (hnd.1 (f, e1) h1)
    · exact ih hnd.2 h1 h2

theorem evalRecLit_apply {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (sem : Semantics d sizes A) (s t : State V sizes A) (env : Env sizes A) :
    ∀ (fs : List (Nat × Expr d V)) (fid : Nat) (sub : Expr d V),
      fieldsNodup fs = true →
      lookupRecField fid fs = some sub →
      Val.apply (evalExpr sem.ops s t env (.recLit fs)) (Val.atom (sem.ops.atomVal fid)) =
        evalExpr sem.ops s t env sub := by
  intro fs fid sub hnd hlk
  have hsv : Val.isSingleValuedFn (Val.fn (evalRecPairsRec sem.ops s t (fun _ => Val.err) env fs)) := by
    refine ⟨?_, fun k w1 w2 h1 h2 => ?_⟩
    change Val.isFn (Val.fn _); rfl
    rw [Val.mapsTo_fn_iff] at h1 h2
    have hmem : ∀ {l : List (Nat × Expr d V)} {k w},
        (k, w) ∈ evalRecPairsRec sem.ops s t (fun _ => Val.err) env l →
        ∃ p ∈ l, k = Val.atom (sem.ops.atomVal p.1) ∧ w = evalExpr sem.ops s t env p.2 := by
      intro l k w hm
      induction l with
      | nil => cases hm
      | cons hd tl ih =>
        rcases List.mem_cons.mp hm with heq | htl
        · injection heq with hk hw; exact ⟨hd, List.mem_cons_self .., hk, hw⟩
        · rcases ih htl with ⟨p, hp, hpk, hpw⟩; exact ⟨p, List.mem_cons_of_mem _ hp, hpk, hpw⟩
    rcases hmem h1 with ⟨⟨f1, e1⟩, hp1, hk1, hw1⟩
    rcases hmem h2 with ⟨⟨f2, e2⟩, hp2, hk2, hw2⟩
    have hf12 : f1 = f2 := by
      have ha : Val.atom (sem.ops.atomVal f1) = Val.atom (sem.ops.atomVal f2) := hk1.symm.trans hk2
      exact sem.atomVal_inj f1 f2 (@Quotient.exact _ (valSetoid (Key sizes) A) (.atom _) (.atom _) ha)
    subst hf12
    have he12 : e1 = e2 := fieldsNodup_lookup_eq fs hnd hp1 hp2
    rw [hw1, hw2, he12]
  have hmem_lk : (fid, sub) ∈ fs := by
    clear hnd hsv
    induction fs with
    | nil => simp [lookupRecField] at hlk
    | cons hd tl ih =>
      rcases hd with ⟨k, e⟩
      simp only [lookupRecField] at hlk
      by_cases hk : (k == fid) = true
      · have hkf : k = fid := beq_iff_eq.mp hk
        simp only [hk, ↓reduceIte, Option.some.injEq] at hlk
        rw [hkf, hlk]
        exact List.mem_cons_self ..
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlk
        exact List.mem_cons_of_mem _ (ih hlk)
  have hmaps : Val.mapsTo (evalExpr sem.ops s t env (.recLit fs))
      (Val.atom (sem.ops.atomVal fid)) (evalExpr sem.ops s t env sub) := by
    simp only [evalExpr, evalExprRec]
    rw [Val.mapsTo_fn_iff]
    clear hnd hsv hlk
    induction fs with
    | nil => cases hmem_lk
    | cons hd tl ih =>
      rcases List.mem_cons.mp hmem_lk with rfl | htl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih htl)
  exact Val.apply_of_mapsTo hsv hmaps

theorem evalExpr_peelRecProj {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (sem : Semantics d sizes A) (s t : State V sizes A) (env : Env sizes A) :
    ∀ e : Expr d V,
      evalExpr sem.ops s t env (peelRecProj e) = evalExpr sem.ops s t env e := by
  intro e
  cases e with
  | fnApp f arg =>
    have ihf := evalExpr_peelRecProj sem s t env f
    have iha := evalExpr_peelRecProj sem s t env arg
    have hbase : Val.apply (evalExpr sem.ops s t env (peelRecProj f))
        (evalExpr sem.ops s t env (peelRecProj arg)) =
        evalExpr sem.ops s t env (.fnApp f arg) := by
      change Val.apply (evalExpr sem.ops s t env (peelRecProj f))
          (evalExpr sem.ops s t env (peelRecProj arg)) =
        Val.apply (evalExpr sem.ops s t env f) (evalExpr sem.ops s t env arg)
      rw [ihf, iha]
    unfold peelRecProj
    dsimp only
    generalize peelRecProj f = f' at hbase ⊢
    generalize peelRecProj arg = arg' at hbase ⊢
    cases f' with
    | recLit fs =>
      cases arg' with
      | atom fid =>
        by_cases hnd : fieldsNodup fs = true
        · simp only [hnd, ↓reduceIte]
          cases hlk : lookupRecField fid fs with
          | none => exact hbase
          | some sub =>
            rw [← evalRecLit_apply sem s t env fs fid sub hnd hlk]
            exact hbase
        · simp only [hnd, Bool.false_eq_true, ↓reduceIte]
          exact hbase
      | _ => exact hbase
    | _ => exact hbase
  | _ => rfl

theorem evalExpr_exprEqbRecProj {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [DecidableEq V] [HasNatAtom A]
    (sem : Semantics d sizes A) (s t : State V sizes A) (env : Env sizes A)
    {a b : Expr d V} (h : exprEqbRecProj a b = true) :
    evalExpr sem.ops s t env a = evalExpr sem.ops s t env b := by
  simp only [exprEqbRecProj, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · rw [exprEqb_sound h1]
  · rw [← evalExpr_peelRecProj sem s t env a, ← evalExpr_peelRecProj sem s t env b, exprEqb_sound h2]

theorem evalExpr_isAppChainOf_atom {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [DecidableEq V] [HasNatAtom A]
    (sem : Semantics d sizes A) (s t : State V sizes A) (env : Env sizes A)
    (target : Expr d V) (a : A) (heq : evalExpr sem.ops s t env target = Val.atom a) :
    ∀ {e : Expr d V}, isAppChainOf target e = true →
      evalExpr sem.ops s t env e = Val.err := by
  intro e hc
  cases e with
  | fnApp f arg =>
    simp only [isAppChainOf, Bool.or_eq_true] at hc
    simp only [evalExpr, evalExprRec]
    rcases hc with h1 | h2
    · have hf : evalExpr sem.ops s t env f = Val.atom a :=
        (evalExpr_exprEqbRecProj sem s t env h1).trans heq
      rw [show evalExprRec sem.ops s t (fun _ => Val.err) env f = Val.atom a from hf]
      exact Val.apply_atom_eq_err a _
    · have hf : evalExpr sem.ops s t env f = Val.err :=
        evalExpr_isAppChainOf_atom sem s t env target a heq h2
      rw [show evalExprRec sem.ops s t (fun _ => Val.err) env f = Val.err from hf]
      exact Val.apply_err_eq_err _
  | _ => simp [isAppChainOf] at hc

theorem formContainsNeqAtom_sound {d : Nat} {sizes : Fin d → Nat} {V A : Type} [DecidableEq V] [HasNatAtom A]
    (sem : Semantics d sizes A) (s t : State V sizes A) (env : Env sizes A)
    (target : Expr d V) (atomId : Nat) :
    ∀ {f : Form d V}, formContainsNeqAtom target atomId f = true →
      evalForm sem.ops s t env f →
      evalExpr sem.ops s t env target ≠ Val.atom (sem.ops.atomVal atomId)
  | .conj a b, hc, hf => by
    simp only [formContainsNeqAtom, Bool.or_eq_true] at hc
    rcases hc with ha | hb
    · exact formContainsNeqAtom_sound sem s t env target atomId ha hf.1
    · exact formContainsNeqAtom_sound sem s t env target atomId hb hf.2
  | .neg inner, hc, hf => by
    cases inner with
    | eq a b =>
      simp only [formContainsNeqAtom, Bool.or_eq_true] at hc
      rcases hc with h1 | h2
      · cases b with
        | atom k =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          rcases h1 with ⟨rfl, ha⟩
          have hea := evalExpr_exprEqbRecProj sem s t env ha
          intro heq
          exact hf (hea.trans heq)
        | _ => simp at h1
      · cases a with
        | atom k =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h2
          rcases h2 with ⟨rfl, hb⟩
          have heb := evalExpr_exprEqbRecProj sem s t env hb
          intro heq
          exact hf (heb.trans heq).symm
        | _ => simp at h2
    | _ => simp [formContainsNeqAtom] at hc
  | .eq a b, hc, hf => by
    simp only [formContainsNeqAtom, Bool.or_eq_true] at hc
    rcases hc with h1 | h2
    · cases b with
      | atom k =>
        intro heq
        have herr := evalExpr_isAppChainOf_atom sem s t env target (sem.ops.atomVal atomId) heq h1
        exact Val.err_ne_atom _ (herr.symm.trans hf)
      | _ => simp at h1
    · cases a with
      | atom k =>
        intro heq
        have herr := evalExpr_isAppChainOf_atom sem s t env target (sem.ops.atomVal atomId) heq h2
        exact Val.err_ne_atom _ (herr.symm.trans hf.symm)
      | _ => simp at h2
  | .mem a sp, hc, hf => by
    cases sp with
    | enum es =>
      simp only [formContainsNeqAtom, Bool.and_eq_true, List.all_eq_true] at hc
      intro heq
      have herr := evalExpr_isAppChainOf_atom sem s t env target (sem.ops.atomVal atomId) heq hc.1
      simp only [evalForm, evalFormRec, evalSetPredRec] at hf
      rw [show evalExprRec sem.ops s t (fun _ => Val.err) env a = Val.err from herr] at hf
      have hall := hc.2
      clear hc heq herr
      induction es with
      | nil => cases hf
      | cons hd tl ih =>
        rcases List.mem_cons.mp hf with h1 | h2
        · have hhd := hall hd (List.mem_cons_self ..)
          cases hd with
          | atom _ => exact Val.err_ne_atom _ h1
          | _ => cases hhd
        · exact ih h2 (fun e he => hall e (List.mem_cons_of_mem _ he))
    | expr e =>
      cases e with
      | setEnum es =>
        simp only [formContainsNeqAtom, Bool.and_eq_true, List.all_eq_true] at hc
        intro heq
        have herr := evalExpr_isAppChainOf_atom sem s t env target (sem.ops.atomVal atomId) heq hc.1
        simp only [evalForm, evalFormRec, evalSetPredRec, evalExprRec] at hf
        rw [show evalExprRec sem.ops s t (fun _ => Val.err) env a = Val.err from herr, Val.mem_set_iff] at hf
        have hall := hc.2
        clear hc heq herr
        induction es with
        | nil => cases hf
        | cons hd tl ih =>
          rcases List.mem_cons.mp hf with h1 | h2
          · have hhd := hall hd (List.mem_cons_self ..)
            cases hd with
            | atom _ => exact Val.err_ne_atom _ h1
            | _ => cases hhd
          · exact ih h2 (fun e he => hall e (List.mem_cons_of_mem _ he))
      | _ => simp [formContainsNeqAtom] at hc
    | _ => simp [formContainsNeqAtom] at hc
  | .truth _, hc, _ => by simp [formContainsNeqAtom] at hc
  | .ofExpr _, hc, _ => by simp [formContainsNeqAtom] at hc
  | .subsetEq _ _, hc, _ => by simp [formContainsNeqAtom] at hc
  | .isFiniteSet _, hc, _ => by simp [formContainsNeqAtom] at hc
  | .isABag _, hc, _ => by simp [formContainsNeqAtom] at hc
  | .bagIn _ _, hc, _ => by simp [formContainsNeqAtom] at hc
  | .sqSubseteq _ _, hc, _ => by simp [formContainsNeqAtom] at hc
  | .disj _ _, hc, _ => by simp [formContainsNeqAtom] at hc
  | .impl _ _, hc, _ => by simp [formContainsNeqAtom] at hc
  | .iff _ _, hc, _ => by simp [formContainsNeqAtom] at hc
  | .ite _ _ _, hc, _ => by simp [formContainsNeqAtom] at hc
  | .letBind _ _, hc, _ => by simp [formContainsNeqAtom] at hc
  | .all _ _, hc, _ => by simp [formContainsNeqAtom] at hc
  | .some _ _, hc, _ => by simp [formContainsNeqAtom] at hc
  | .atomRel _ _, hc, _ => by simp [formContainsNeqAtom] at hc

theorem exprNeqAtom_sound {d : Nat} {sizes : Fin d → Nat} {V A : Type} [DecidableEq V] [HasNatAtom A]
    (sem : Semantics d sizes A) (s t : State V sizes A) (env : Env sizes A)
    (atomId : Nat) (guard : Form d V) (hg : evalForm sem.ops s t env guard) :
    ∀ {e : Expr d V}, exprNeqAtom atomId guard e = true →
      evalExpr sem.ops s t env e ≠ Val.atom (sem.ops.atomVal atomId)
  | .atom k, he => by
    simp only [exprNeqAtom, bne_iff_ne] at he
    intro heq
    have ha : sem.ops.atomVal k = sem.ops.atomVal atomId :=
      @Quotient.exact _ (valSetoid (Key sizes) A) (.atom _) (.atom _) heq
    exact he (sem.atomVal_inj k atomId ha)
  | .ite c y n, he => by
    simp only [exprNeqAtom, Bool.and_eq_true] at he
    simp only [evalExpr, evalExprRec]
    by_cases hc : evalFormRec sem.ops s t (fun _ => Val.err) env c
    · simp only [hc, ↓reduceIte]
      exact exprNeqAtom_sound sem s t env atomId guard hg he.1
    · simp only [hc, ↓reduceIte]
      exact exprNeqAtom_sound sem s t env atomId guard hg he.2
  | .err, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .var _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .primeVar _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .localVar _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .groupSet _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .seqLit _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .setEnum _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .recLit _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .colonGt _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .atAt _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .fnApp _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .domain _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .except _ _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .fnConstruct _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .setFilter _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .setMap _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .cup _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .cap _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .setMinus _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .union _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .powerset _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .cartesian _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .fnSet _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .recSet _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .card _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .len _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .head _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .tail _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .append _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .concat _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .subseq _ _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .selectSeq _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .foldSeq _ _ _ _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .foldSetAC _ _ _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .copiesIn _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .bagCup _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .bagDiff _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .bagUnion _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .bagCard _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .bagOfAll _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .foldBag _ _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .letBind _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .ofForm _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .atomOp _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .atomSetOp _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .atomSetAgg _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .atomChoose _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .chooseKeyFree _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .fixSet _ _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .iterRec _ _ _ _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .letRec _ _ _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg
  | .recCall _, he => by
    simp only [exprNeqAtom, Bool.or_eq_true] at he
    rcases he with hna | hfc
    · exact isNonAtomExpr_sound sem.ops s t env hna _
    · exact formContainsNeqAtom_sound sem s t env _ atomId hfc hg

def applyPathVal {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (v : Val sizes A) : List Nat → Val sizes A
  | [] => v
  | fid :: rest => applyPathVal ops (Val.apply v (Val.atom (ops.atomVal fid))) rest

theorem applyPathExpr_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A) :
    ∀ (path : List Nat) (e : Expr d V),
      evalExpr ops s t env (applyPathExpr e path) = applyPathVal ops (evalExpr ops s t env e) path
  | [], _ => rfl
  | fid :: rest, e => applyPathExpr_eval ops s t env rest (.fnApp e (.atom fid))

theorem applyPathVal_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (p : GroupPerm sizes) :
    ∀ (path : List Nat) (v : Val sizes A),
      applyPathVal ops (renameVal p v) path = renameVal p (applyPathVal ops v path)
  | [], _ => rfl
  | fid :: rest, v => by
    simp only [applyPathVal]
    have ha : Val.atom (ops.atomVal fid) = renameVal p (Val.atom (ops.atomVal fid)) := rfl
    rw [ha, Val.apply_rename]
    exact applyPathVal_rename ops p rest _

theorem exprExtractsTo_sound {d : Nat} {sizes : Fin d → Nat} {V A : Type} [DecidableEq V] [HasNatAtom A]
    (sem : Semantics d sizes A) (s t : State V sizes A) (env : Env sizes A) :
    ∀ (path : List Nat) (e target : Expr d V),
      exprExtractsTo e path target = true →
      applyPathVal sem.ops (evalExpr sem.ops s t env e) path = evalExpr sem.ops s t env target
  | [], e, target, h => by
    simp only [exprExtractsTo] at h
    rw [exprEqb_sound h]; rfl
  | fid :: rest, e, target, h => by
    unfold exprExtractsTo at h
    by_cases hdirect : exprEqb (applyPathExpr e (fid :: rest)) target = true
    · rw [← exprEqb_sound hdirect, applyPathExpr_eval]
    · simp only [hdirect, Bool.false_eq_true, ↓reduceIte] at h
      cases e with
      | recLit fs =>
        by_cases hnd : fieldsNodup fs = true
        · simp only [hnd, ↓reduceIte] at h
          cases hlk : lookupRecField fid fs with
          | none => rw [hlk] at h; cases h
          | some sub =>
            rw [hlk] at h
            simp only [applyPathVal]
            rw [evalRecLit_apply sem s t env fs fid sub hnd hlk]
            exact exprExtractsTo_sound sem s t env rest sub target h
        · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h
      | _ => cases h

theorem formProvesEq_sound {d : Nat} {sizes : Fin d → Nat} {V A : Type} [DecidableEq V] [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A)
    (lhs rhs : Expr d V) :
    ∀ {f : Form d V}, formProvesEq lhs rhs f = true →
      evalForm ops s t env f →
      evalExpr ops s t env lhs = evalExpr ops s t env rhs
  | .conj a b, hp, hf => by
    simp only [formProvesEq, Bool.or_eq_true] at hp
    rcases hp with ha | hb
    · exact formProvesEq_sound ops s t env lhs rhs ha hf.1
    · exact formProvesEq_sound ops s t env lhs rhs hb hf.2
  | .eq a b, hp, hf => by
    simp only [formProvesEq, Bool.or_eq_true, Bool.and_eq_true] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [exprEqb_sound h1, exprEqb_sound h2] at hf; exact hf
    · rw [exprEqb_sound h1, exprEqb_sound h2] at hf; exact hf.symm
  | .truth _, hp, _ => by simp [formProvesEq] at hp
  | .ofExpr _, hp, _ => by simp [formProvesEq] at hp
  | .mem _ _, hp, _ => by simp [formProvesEq] at hp
  | .subsetEq _ _, hp, _ => by simp [formProvesEq] at hp
  | .isFiniteSet _, hp, _ => by simp [formProvesEq] at hp
  | .isABag _, hp, _ => by simp [formProvesEq] at hp
  | .bagIn _ _, hp, _ => by simp [formProvesEq] at hp
  | .sqSubseteq _ _, hp, _ => by simp [formProvesEq] at hp
  | .disj _ _, hp, _ => by simp [formProvesEq] at hp
  | .neg _, hp, _ => by simp [formProvesEq] at hp
  | .impl _ _, hp, _ => by simp [formProvesEq] at hp
  | .iff _ _, hp, _ => by simp [formProvesEq] at hp
  | .ite _ _ _, hp, _ => by simp [formProvesEq] at hp
  | .letBind _ _, hp, _ => by simp [formProvesEq] at hp
  | .all _ _, hp, _ => by simp [formProvesEq] at hp
  | .some _ _, hp, _ => by simp [formProvesEq] at hp
  | .atomRel _ _, hp, _ => by simp [formProvesEq] at hp



/-! ### Helper lemmas for constructor values -/

theorem val_fnConstruct_set_eq {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (xs : List (Val sizes A)) (f : Val sizes A → Val sizes A) :
    Val.fnConstruct (Val.set xs) f = Val.fn (xs.map fun v => (v, f v)) := by
  change Val.fn (List.map (fun v => (v, f v)) (List.map mkVal (List.map valOut xs))) =
    Val.fn (List.map (fun v => (v, f v)) xs)
  congr 1
  simp only [List.map_map, Function.comp_def, valOut_eq]

theorem val_fn_map_singleValued {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (xs : List (Val sizes A)) (f : Val sizes A → Val sizes A) :
    Val.isSingleValuedFn (Val.fn (xs.map fun v => (v, f v))) := by
  refine ⟨?_, ?_⟩
  · change Val.isFn (Val.fn _); rfl
  · intro k w1 w2 h1 h2
    rw [Val.mapsTo_fn_iff] at h1 h2
    rcases List.mem_map.mp h1 with ⟨v1, _, hv1⟩
    rcases List.mem_map.mp h2 with ⟨v2, _, hv2⟩
    have hk1 : k = v1 := (congrArg Prod.fst hv1).symm
    have hk2 : k = v2 := (congrArg Prod.fst hv2).symm
    have hw1 : w1 = f v1 := (congrArg Prod.snd hv1).symm
    have hw2 : w2 = f v2 := (congrArg Prod.snd hv2).symm
    rw [hw1, hw2, ← hk1, hk2]

theorem val_domain_fn_map {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (xs : List (Val sizes A)) (f : Val sizes A → Val sizes A) :
    Val.domain (Val.fn (xs.map fun v => (v, f v))) = Val.set xs := by
  unfold Val.domain
  simp only [Val.fn, mkVal]
  change Val.set (List.map (fun kv => mkVal kv.fst)
    (List.map (fun kv => (valOut kv.fst, valOut kv.snd))
      (List.map (fun v => (v, f v)) xs))) = Val.set xs
  rw [Val.set_eq_iff]
  intro x
  simp only [List.mem_map, List.map_map, Function.comp_def, valOut_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hx; exact ⟨x, hx, rfl⟩

theorem val_fnConstruct_set_singleValued {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (xs : List (Val sizes A)) (f : Val sizes A → Val sizes A) :
    Val.isSingleValuedFn (Val.fnConstruct (Val.set xs) f) := by
  rw [val_fnConstruct_set_eq]
  exact val_fn_map_singleValued xs f

theorem val_fnConstruct_set_apply {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (xs : List (Val sizes A)) (f : Val sizes A → Val sizes A) {k : Val sizes A} (hk : k ∈ xs) :
    Val.apply (Val.fnConstruct (Val.set xs) f) k = f k := by
  rw [val_fnConstruct_set_eq]
  have hsv := val_fn_map_singleValued xs f
  have hm : Val.mapsTo (Val.fn (xs.map fun v => (v, f v))) k (f k) := by
    rw [Val.mapsTo_fn_iff]
    exact List.mem_map.mpr ⟨k, hk, rfl⟩
  exact Val.apply_of_mapsTo hsv hm

def allocKeyList {d : Nat} {A : Type} [HasNatAtom A] (sizes : Fin d → Nat) (g0 : Fin d) :
    List (Val sizes A) :=
  (List.finRange d).flatMap (fun g =>
    if singleMask g0 g then (List.finRange (sizes g)).map (fun i => Val.key ⟨g, i⟩) else [])

theorem mem_allocKeyList {d : Nat} {A : Type} [HasNatAtom A] {sizes : Fin d → Nat}
    {g0 : Fin d} (k : Fin (sizes g0)) :
    Val.key (A := A) ⟨g0, k⟩ ∈ allocKeyList sizes g0 := by
  simp only [allocKeyList]
  refine List.mem_flatMap.mpr ⟨g0, List.mem_finRange g0, ?_⟩
  have hif : singleMask g0 g0 = true := by simp [singleMask]
  simp only [hif, ↓reduceIte, List.mem_map]
  exact ⟨k, List.mem_finRange k, rfl⟩

theorem val_fnConstruct_groupSet_singleValued {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (g0 : Fin d) (a : A) :
    Val.isSingleValuedFn (Val.fnConstruct (Val.groupSet (sizes := sizes) (A := A) (singleMask g0))
      (fun _ => Val.atom a)) := by
  change Val.isSingleValuedFn (Val.fnConstruct (Val.set (allocKeyList sizes g0)) (fun _ => Val.atom a))
  exact val_fnConstruct_set_singleValued _ _

theorem val_domain_fnConstruct_groupSet {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (g0 : Fin d) (a : A) :
    Val.domain (Val.fnConstruct (Val.groupSet (sizes := sizes) (A := A) (singleMask g0))
      (fun _ => Val.atom a)) = Val.groupSet (sizes := sizes) (A := A) (singleMask g0) := by
  change Val.domain (Val.fnConstruct (Val.set (allocKeyList sizes g0)) (fun _ => Val.atom a)) =
    Val.set (allocKeyList sizes g0)
  rw [val_fnConstruct_set_eq]
  exact val_domain_fn_map _ _

theorem val_fnConstruct_groupSet_apply {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (g0 : Fin d) (a : A) (k : Fin (sizes g0)) :
    Val.apply (Val.fnConstruct (Val.groupSet (sizes := sizes) (A := A) (singleMask g0))
      (fun _ => Val.atom a)) (Val.key ⟨g0, k⟩) = Val.atom a := by
  change Val.apply (Val.fnConstruct (Val.set (allocKeyList sizes g0)) (fun _ => Val.atom a))
    (Val.key ⟨g0, k⟩) = Val.atom a
  exact val_fnConstruct_set_apply _ _ (mem_allocKeyList k)


/-! ### Section 8: Concrete model semantics and inductive allocator invariants -/

structure Model (d : Nat) (sizes : Fin d → Nat) (V A : Type) [HasNatAtom A] [DecidableEq V]
    (consts : List (ConstVal sizes)) where
  sem : Semantics d sizes A
  sp : Spec d sizes V consts
  allVars : List V
  completeVars : ∀ v : V, v ∈ allVars
  hcheck : checkModel allVars sp = true

namespace Model
variable {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
  {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)

abbrev cLen := consts.length
abbrev Ext := ExtVar V consts.length
abbrev RawState := State V sizes A
abbrev RState (_m : Model d sizes V A consts) := State V sizes A

def liftS (s : RawState (V := V) (sizes := sizes) (A := A)) : State (Ext (V := V) (consts := consts)) sizes A :=
  liftState consts m.sem.ops s

def emptyV : Val sizes A :=
  Val.atom (m.sem.ops.atomVal m.sp.emptyAtom)

def tblEntry (s : RawState (V := V) (sizes := sizes) (A := A)) (k : Fin (sizes m.sp.gAlloc)) : Val sizes A :=
  Val.apply (s m.sp.tblVar) (Val.key ⟨m.sp.gAlloc, k⟩)

def keyV (k : Fin (sizes m.sp.gAlloc)) : Val sizes A :=
  Val.key ⟨m.sp.gAlloc, k⟩

def mapDefaultAtom (md : MapDefaultSpec d V) : Val sizes A :=
  Val.atom (m.sem.ops.atomVal md.defaultAtom)

/-! #### Branch semantics -/

def EvalInitBounds (m : Model d sizes V A consts) (s : RawState (V := V) (sizes := sizes) (A := A)) :
    List (SetPred d (Ext (V := V) (consts := consts))) → Env sizes A → Env sizes A → Prop
  | [], env, env' => env' = env
  | dom :: ds, env, env' =>
      ∃ w : Val sizes A,
        evalSetPred m.sem.ops (m.liftS s) (m.liftS s) env dom w ∧
        EvalInitBounds m s ds (push env w) env'

def EvalBound (m : Model d sizes V A consts) (s : RawState (V := V) (sizes := sizes) (A := A)) (env : Env sizes A) :
    StepBound d consts.length V → Val sizes A → Prop
  | .freeDom dom, w =>
      evalSetPred m.sem.ops (m.liftS s) (m.liftS s) env dom w
  | .allocSortKey, w =>
      ∃ k : Fin (sizes m.sp.gAlloc), w = Val.key ⟨m.sp.gAlloc, k⟩
  | .memSetVar v, w =>
      Val.mem w (m.liftS s (.inl v))
  | .memMapSetVar v idx, w =>
      Val.mem w (Val.apply (m.liftS s (.inl v))
        (evalExpr m.sem.ops (m.liftS s) (m.liftS s) env idx))

def EvalBounds (m : Model d sizes V A consts) (s : RawState (V := V) (sizes := sizes) (A := A)) :
    List (StepBound d consts.length V) → Env sizes A → Env sizes A → Prop
  | [], env, env' => env' = env
  | b :: bs, env, env' =>
      ∃ w : Val sizes A,
        EvalBound m s env b w ∧ EvalBounds m s bs (push env w) env'

def InitBranchRel (s : RawState (V := V) (sizes := sizes) (A := A))
    (ib : InitBranch d consts.length V) : Prop :=
  ∃ env : Env sizes A,
    EvalInitBounds m s ib.bounds emptyEnv env ∧
    evalForm m.sem.ops (m.liftS s) (m.liftS s) env ib.guard ∧
    ∀ v : V, s v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) env (ib.inits v)

def StepBranchRel (s t : RawState (V := V) (sizes := sizes) (A := A))
    (b : StepBranch d consts.length V) : Prop :=
  ∃ envPre envUpd : Env sizes A,
    EvalBounds m s b.bounds emptyEnv envPre ∧
    evalForm m.sem.ops (m.liftS s) (m.liftS s) envPre b.preGuard ∧
    (match b.allocVal with
     | none => envUpd = envPre
     | some vExpr =>
         let vVal := evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr
         vVal ≠ m.emptyV ∧
         ∃ k : Fin (sizes m.sp.gAlloc),
           allocKey m.sp.gAlloc m.sem.valRank (m.liftS s (.inl m.sp.tblVar)) m.emptyV vVal = some k ∧
           envUpd = push envPre (Val.key ⟨m.sp.gAlloc, k⟩)) ∧
    evalForm m.sem.ops (m.liftS s) (m.liftS s) envUpd b.postGuard ∧
    ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (b.updates v)

/-! #### Inductive invariants -/

def tblTotal (s : RawState (V := V) (sizes := sizes) (A := A)) : Prop :=
  Val.isSingleValuedFn (s m.sp.tblVar) ∧
  Val.domain (s m.sp.tblVar) = Val.groupSet (singleMask m.sp.gAlloc)

def tblInj (s : RawState (V := V) (sizes := sizes) (A := A)) : Prop :=
  ∀ k1 k2 : Fin (sizes m.sp.gAlloc),
    m.tblEntry s k1 ≠ m.emptyV → m.tblEntry s k1 = m.tblEntry s k2 → k1 = k2

def freeSwap (s : RawState (V := V) (sizes := sizes) (A := A)) : Prop :=
  ∀ (a b : Fin (sizes m.sp.gAlloc)),
    m.tblEntry s a = m.emptyV → m.tblEntry s b = m.emptyV →
    ∀ v : V, renameVal (swapPerm m.sp.gAlloc a b) (s v) = s v

def mdAtKey (s : RawState (V := V) (sizes := sizes) (A := A))
    (md : MapDefaultSpec d V) (k : Fin (sizes m.sp.gAlloc)) : Prop :=
  match md.outerSort with
  | none =>
      Val.apply (s md.var) (Val.key ⟨m.sp.gAlloc, k⟩) = m.mapDefaultAtom md
  | some gO =>
      ∀ o : Fin (sizes gO),
        Val.apply (Val.apply (s md.var) (Val.key ⟨gO, o⟩)) (Val.key ⟨m.sp.gAlloc, k⟩) =
          m.mapDefaultAtom md

def mdTotal (s : RawState (V := V) (sizes := sizes) (A := A))
    (md : MapDefaultSpec d V) : Prop :=
  match md.outerSort with
  | none =>
      Val.isSingleValuedFn (s md.var) ∧
      Val.domain (s md.var) = Val.groupSet (singleMask m.sp.gAlloc)
  | some gO =>
      Val.isSingleValuedFn (s md.var) ∧
      Val.domain (s md.var) = Val.groupSet (singleMask gO) ∧
      ∀ o : Fin (sizes gO),
        Val.isSingleValuedFn (Val.apply (s md.var) (Val.key ⟨gO, o⟩)) ∧
        Val.domain (Val.apply (s md.var) (Val.key ⟨gO, o⟩)) =
          Val.groupSet (singleMask m.sp.gAlloc)

def mapDefaultsHold (s : RawState (V := V) (sizes := sizes) (A := A)) : Prop :=
  ∀ md ∈ m.sp.mapDefaults,
    m.mdTotal s md ∧
    ∀ k : Fin (sizes m.sp.gAlloc), m.tblEntry s k = m.emptyV → m.mdAtKey s md k

def efFixedAt (m : Model d sizes V A consts) (s : RawState (V := V) (sizes := sizes) (A := A))
    (ef : ElemFixedSpec d V) (a b : Fin (sizes m.sp.gAlloc))
    (hfreeA : m.tblEntry s a = m.emptyV) (hfreeB : m.tblEntry s b = m.emptyV) : Prop :=
  match ef.outerSort with
  | none =>
      Val.isSet (s ef.var) ∧
      ∀ w : Val sizes A, Val.mem w (s ef.var) →
        renameVal (swapPerm m.sp.gAlloc a b) w = w
  | some gO =>
      Val.isSingleValuedFn (s ef.var) ∧
      Val.domain (s ef.var) = Val.groupSet (singleMask gO) ∧
      ∀ o : Fin (sizes gO),
        let st := Val.apply (s ef.var) (Val.key ⟨gO, o⟩)
        Val.isSet st ∧
        ∀ w : Val sizes A, Val.mem w st →
          renameVal (swapPerm m.sp.gAlloc a b) w = w

def efTotal (m : Model d sizes V A consts) (s : RawState (V := V) (sizes := sizes) (A := A))
    (ef : ElemFixedSpec d V) : Prop :=
  match ef.outerSort with
  | none => Val.isSet (s ef.var)
  | some gO =>
      Val.isSingleValuedFn (s ef.var) ∧
      Val.domain (s ef.var) = Val.groupSet (singleMask gO) ∧
      ∀ o : Fin (sizes gO),
        Val.isSet (Val.apply (s ef.var) (Val.key ⟨gO, o⟩))

def elemFixedHold (s : RawState (V := V) (sizes := sizes) (A := A)) : Prop :=
  ∀ ef ∈ m.sp.elemFixedVars,
    efTotal m s ef ∧
    ∀ (a b : Fin (sizes m.sp.gAlloc)) (ha : m.tblEntry s a = m.emptyV)
      (hb : m.tblEntry s b = m.emptyV),
      efFixedAt m s ef a b ha hb

def lastValid (s : RawState (V := V) (sizes := sizes) (A := A)) : Prop :=
  match m.sp.lastVar with
  | none => True
  | some (lv, emptyKey) =>
      s lv = Val.atom (m.sem.ops.atomVal emptyKey) ∨
      ∃ k : Fin (sizes m.sp.gAlloc), s lv = m.keyV k

def mapEntryFlat (s : RawState (V := V) (sizes := sizes) (A := A))
    (v : V) (k : Fin (sizes m.sp.gAlloc)) : Val sizes A :=
  Val.apply (s v) (Val.key ⟨m.sp.gAlloc, k⟩)

def mapEntryOuter (s : RawState (V := V) (sizes := sizes) (A := A))
    (v : V) {gO : Fin d} (o : Fin (sizes gO)) (k : Fin (sizes m.sp.gAlloc)) : Val sizes A :=
  Val.apply (Val.apply (s v) (Val.key ⟨gO, o⟩)) (Val.key ⟨m.sp.gAlloc, k⟩)

def witnessMapSound (s : RawState (V := V) (sizes := sizes) (A := A))
    (v : V) (outer : Option (Fin d)) (valPath : List Nat) (sentinel : Nat) : Prop :=
  match outer with
  | none =>
      ∀ k : Fin (sizes m.sp.gAlloc),
        let e := m.mapEntryFlat s v k
        e ≠ Val.atom (m.sem.ops.atomVal sentinel) →
          m.tblEntry s k = applyPathVal m.sem.ops e valPath
  | some gO =>
      ∀ (o : Fin (sizes gO)) (k : Fin (sizes m.sp.gAlloc)),
        let e := m.mapEntryOuter s v o k
        e ≠ Val.atom (m.sem.ops.atomVal sentinel) →
          m.tblEntry s k = applyPathVal m.sem.ops e valPath

def witnessSetSoundFlat (s : RawState (V := V) (sizes := sizes) (A := A))
    (v : V) (keyPath valPath : List Nat) : Prop :=
  ∀ w : Val sizes A, Val.mem w (s v) →
    ∀ k : Fin (sizes m.sp.gAlloc),
      applyPathVal m.sem.ops w keyPath = m.keyV k →
        m.tblEntry s k ≠ m.emptyV ∧
        m.tblEntry s k = applyPathVal m.sem.ops w valPath

def witnessSetSoundOuter (s : RawState (V := V) (sizes := sizes) (A := A))
    (v : V) {gO : Fin d} (keyPath valPath : List Nat) : Prop :=
  ∀ (o : Fin (sizes gO)) (w : Val sizes A),
    Val.mem w (Val.apply (s v) (Val.key ⟨gO, o⟩)) →
    ∀ k : Fin (sizes m.sp.gAlloc),
      applyPathVal m.sem.ops w keyPath = m.keyV k →
        m.tblEntry s k ≠ m.emptyV ∧
        m.tblEntry s k = applyPathVal m.sem.ops w valPath

def witnessSound (s : RawState (V := V) (sizes := sizes) (A := A)) : Prop :=
  ∀ ws ∈ m.sp.witnessSources,
    match ws with
    | .mapSource v outer valPath sentinel =>
        m.witnessMapSound s v outer valPath sentinel
    | .setSource v outer keyPath valPath =>
        match outer with
        | none => m.witnessSetSoundFlat s v keyPath valPath
        | some gO => m.witnessSetSoundOuter s v (gO := gO) keyPath valPath

def witnessMapHas (s : RawState (V := V) (sizes := sizes) (A := A))
    (v : V) (outer : Option (Fin d)) (valPath : List Nat) (sentinel : Nat)
    (k : Fin (sizes m.sp.gAlloc)) : Prop :=
  match outer with
  | none =>
      let e := m.mapEntryFlat s v k
      e ≠ Val.atom (m.sem.ops.atomVal sentinel) ∧
      applyPathVal m.sem.ops e valPath = m.tblEntry s k
  | some gO =>
      ∃ o : Fin (sizes gO),
        let e := m.mapEntryOuter s v o k
        e ≠ Val.atom (m.sem.ops.atomVal sentinel) ∧
        applyPathVal m.sem.ops e valPath = m.tblEntry s k

def witnessSetHas (s : RawState (V := V) (sizes := sizes) (A := A))
    (v : V) (outer : Option (Fin d)) (keyPath valPath : List Nat)
    (k : Fin (sizes m.sp.gAlloc)) : Prop :=
  match outer with
  | none =>
      ∃ w : Val sizes A,
        Val.mem w (s v) ∧
        applyPathVal m.sem.ops w keyPath = m.keyV k ∧
        applyPathVal m.sem.ops w valPath = m.tblEntry s k
  | some gO =>
      ∃ (o : Fin (sizes gO)) (w : Val sizes A),
        Val.mem w (Val.apply (s v) (Val.key ⟨gO, o⟩)) ∧
        applyPathVal m.sem.ops w keyPath = m.keyV k ∧
        applyPathVal m.sem.ops w valPath = m.tblEntry s k

def witnessComplete (s : RawState (V := V) (sizes := sizes) (A := A)) : Prop :=
  ∀ k : Fin (sizes m.sp.gAlloc), m.tblEntry s k ≠ m.emptyV →
    ∃ ws ∈ m.sp.witnessSources,
      match ws with
      | .mapSource v outer valPath sentinel =>
          m.witnessMapHas s v outer valPath sentinel k
      | .setSource v outer keyPath valPath =>
          m.witnessSetHas s v outer keyPath valPath k

def omitTbl : Prop := m.sp.retained m.sp.tblVar = false

def valid (s : RawState (V := V) (sizes := sizes) (A := A)) : Prop :=
  m.tblTotal s ∧ m.tblInj s ∧ m.freeSwap s ∧ m.mapDefaultsHold s ∧
  m.elemFixedHold s ∧ m.lastValid s ∧
  (m.omitTbl → m.witnessSound s) ∧
  (m.omitTbl → m.witnessComplete s)

def rawConcrete : System (RawState (V := V) (sizes := sizes) (A := A)) where
  initial s := ∃ ib ∈ m.sp.initBranches, m.InitBranchRel s ib
  next s t := ∃ b ∈ m.sp.stepBranches, m.StepBranchRel s t b
  safe s := evalForm m.sem.ops (m.liftS s) (m.liftS s) emptyEnv m.sp.obsForm

def rawConstrained : ConstrainedSystem (RawState (V := V) (sizes := sizes) (A := A)) where
  toSystem := m.rawConcrete
  initSafe s := evalForm m.sem.ops (m.liftS s) (m.liftS s) emptyEnv m.sp.initObsForm
  constraint s := evalForm m.sem.ops (m.liftS s) (m.liftS s) emptyEnv m.sp.constraintForm
  actionConstraint s t :=
    evalForm m.sem.ops (m.liftS s) (m.liftS t) emptyEnv m.sp.actionConstraintForm
  actionSafe s t :=
    evalForm m.sem.ops (m.liftS s) (m.liftS t) emptyEnv m.sp.actionObsForm

end Model


/-! ### Section 8 proofs: initialization preservation -/

theorem evalExpr_groupSet' {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A) (m : GroupMask d) :
    evalExpr ops s t env (.groupSet m) = Val.groupSet m := rfl

theorem evalExpr_atom' {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A) (id : Nat) :
    evalExpr ops s t env (.atom id) = Val.atom (ops.atomVal id) := rfl

theorem evalExpr_fnConstruct' {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A) (dom body : Expr d V) :
    evalExpr ops s t env (.fnConstruct dom body) =
      Val.fnConstruct (evalExpr ops s t env dom) (fun v => evalExpr ops s t (push env v) body) := rfl

theorem evalExpr_setEnum_nil' {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A) :
    evalExpr ops s t env (.setEnum []) = Val.set [] := rfl

theorem evalExpr_fnConstruct_groupSet_atom {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A)
    (g0 : Fin d) (atomId : Nat) :
    evalExpr ops s t env (.fnConstruct (.groupSet (singleMask g0)) (.atom atomId)) =
      Val.fnConstruct (Val.groupSet (singleMask g0)) (fun _ => Val.atom (ops.atomVal atomId)) := by
  simp only [evalExpr_fnConstruct', evalExpr_groupSet', evalExpr_atom']

theorem evalExpr_fnConstruct_groupSet_setEnum_nil {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A) (g0 : Fin d) :
    evalExpr ops s t env (.fnConstruct (.groupSet (singleMask g0)) (.setEnum [])) =
      Val.fnConstruct (Val.groupSet (singleMask g0)) (fun _ => Val.set []) := by
  simp only [evalExpr_fnConstruct', evalExpr_groupSet', evalExpr_setEnum_nil']

theorem val_fnConstruct_groupSet_singleValued_gen {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (g0 : Fin d) (f : Val sizes A → Val sizes A) :
    Val.isSingleValuedFn (Val.fnConstruct (Val.groupSet (sizes := sizes) (A := A) (singleMask g0)) f) := by
  change Val.isSingleValuedFn (Val.fnConstruct (Val.set (allocKeyList sizes g0)) f)
  exact val_fnConstruct_set_singleValued _ _

theorem val_domain_fnConstruct_groupSet_gen {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (g0 : Fin d) (f : Val sizes A → Val sizes A) :
    Val.domain (Val.fnConstruct (Val.groupSet (sizes := sizes) (A := A) (singleMask g0)) f) =
      Val.groupSet (sizes := sizes) (A := A) (singleMask g0) := by
  change Val.domain (Val.fnConstruct (Val.set (allocKeyList sizes g0)) f) =
    Val.set (allocKeyList sizes g0)
  rw [val_fnConstruct_set_eq]
  exact val_domain_fn_map _ _

theorem val_fnConstruct_groupSet_apply_gen {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (g0 : Fin d) (f : Val sizes A → Val sizes A) (k : Fin (sizes g0)) :
    Val.apply (Val.fnConstruct (Val.groupSet (sizes := sizes) (A := A) (singleMask g0)) f)
      (Val.key ⟨g0, k⟩) = f (Val.key ⟨g0, k⟩) := by
  change Val.apply (Val.fnConstruct (Val.set (allocKeyList sizes g0)) f) (Val.key ⟨g0, k⟩) =
    f (Val.key ⟨g0, k⟩)
  exact val_fnConstruct_set_apply _ _ (mem_allocKeyList k)

theorem rename_fnConstruct_groupSet_const {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (g0 : Fin d) (c : A) :
    renameVal p (Val.fnConstruct (Val.groupSet (singleMask g0)) (fun _ => Val.atom c)) =
      Val.fnConstruct (Val.groupSet (singleMask g0)) (fun _ => Val.atom c) := by
  apply Eq.symm
  have h := Val.fnConstruct_rename p (Val.groupSet (singleMask g0)) (fun _ => Val.atom c)
    (fun _ => Val.atom c) (fun v => (Val.rename_atom p c).symm)
  rw [Val.groupSet_rename] at h
  exact h

theorem rename_fnConstruct_groupSet_emptySet {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (g0 : Fin d) :
    renameVal p (Val.fnConstruct (Val.groupSet (singleMask g0)) (fun _ => (Val.set [] : Val sizes A))) =
      Val.fnConstruct (Val.groupSet (singleMask g0)) (fun _ => (Val.set [] : Val sizes A)) := by
  apply Eq.symm
  have h := Val.fnConstruct_rename p (Val.groupSet (singleMask g0))
    (fun _ => (Val.set [] : Val sizes A)) (fun _ => (Val.set [] : Val sizes A))
    (fun v => by simp [Val.rename_set])
  rw [Val.groupSet_rename] at h
  exact h


theorem evalExpr_fnConstruct_groupSet_nested_atom {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A)
    (gO gAlloc : Fin d) (atomId : Nat) :
    evalExpr ops s t env (.fnConstruct (.groupSet (singleMask gO))
      (.fnConstruct (.groupSet (singleMask gAlloc)) (.atom atomId))) =
      Val.fnConstruct (Val.groupSet (singleMask gO))
        (fun _ => Val.fnConstruct (Val.groupSet (singleMask gAlloc))
          (fun _ => Val.atom (ops.atomVal atomId))) := by
  simp only [evalExpr_fnConstruct', evalExpr_groupSet', evalExpr_atom']

theorem rename_fnConstruct_groupSet_const_fun {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (g0 : Fin d) (f : Val sizes A) (hf : renameVal p f = f) :
    renameVal p (Val.fnConstruct (Val.groupSet (singleMask g0)) (fun _ => f)) =
      Val.fnConstruct (Val.groupSet (singleMask g0)) (fun _ => f) := by
  apply Eq.symm
  have h := Val.fnConstruct_rename p (Val.groupSet (singleMask g0)) (fun _ => f)
    (fun _ => f) (fun v => hf.symm)
  rw [Val.groupSet_rename] at h
  exact h



set_option maxHeartbeats 1000000 in
mutual
theorem exprEqb_sound_of_beq {d : Nat} {V : Type} [DecidableEq V] (hbeq : ∀ {a b : V}, (a == b) = true → a = b) :
    ∀ {a b : Expr d V}, exprEqb a b = true → a = b
  | .err, b, h => by unfold exprEqb at h; split at h <;> first | rfl | exact Bool.noConfusion h
  | .atom _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.atom (beq_iff_eq.mp h))
  | .var _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.var (hbeq h))
  | .primeVar _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.primeVar (hbeq h))
  | .localVar _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.localVar (beq_iff_eq.mp h))
  | .groupSet _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.groupSet (maskEqb_sound h))
  | .seqLit _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.seqLit (exprListEqb_sound_of_beq hbeq h))
  | .setEnum _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.setEnum (exprListEqb_sound_of_beq hbeq h))
  | .recLit _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.recLit (recFieldsEqb_sound_of_beq hbeq h))
  | .colonGt _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .atAt _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .fnApp _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .domain _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.domain (exprEqb_sound_of_beq hbeq h))
  | .except _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1.1, exprEqb_sound_of_beq hbeq h.1.2, exprEqb_sound_of_beq hbeq h.2])
  | .fnConstruct _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .setFilter _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, formEqb_sound_of_beq hbeq h.2])
  | .setMap _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .cup _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .cap _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .setMinus _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .union _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.union (exprEqb_sound_of_beq hbeq h))
  | .powerset _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.powerset (exprEqb_sound_of_beq hbeq h))
  | .cartesian _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.cartesian (exprListEqb_sound_of_beq hbeq h))
  | .fnSet _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .recSet _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.recSet (recFieldsEqb_sound_of_beq hbeq h))
  | .card _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.card (exprEqb_sound_of_beq hbeq h))
  | .len _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.len (exprEqb_sound_of_beq hbeq h))
  | .head _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.head (exprEqb_sound_of_beq hbeq h))
  | .tail _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.tail (exprEqb_sound_of_beq hbeq h))
  | .append _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .concat _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .subseq _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1.1, exprEqb_sound_of_beq hbeq h.1.2, exprEqb_sound_of_beq hbeq h.2])
  | .selectSeq _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, formEqb_sound_of_beq hbeq h.2])
  | .foldSeq _ _ _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [beq_iff_eq.mp h.1.1.1.1, beq_iff_eq.mp h.1.1.1.2, exprEqb_sound_of_beq hbeq h.1.1.2, exprEqb_sound_of_beq hbeq h.1.2, exprEqb_sound_of_beq hbeq h.2])
  | .foldSetAC _ _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [acOpEqb_sound h.1.1.1, exprEqb_sound_of_beq hbeq h.1.1.2, exprEqb_sound_of_beq hbeq h.1.2, exprEqb_sound_of_beq hbeq h.2])
  | .copiesIn _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .bagCup _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .bagDiff _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .bagUnion _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.bagUnion (exprEqb_sound_of_beq hbeq h))
  | .bagCard _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.bagCard (exprEqb_sound_of_beq hbeq h))
  | .bagOfAll _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .foldBag _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [acOpEqb_sound h.1.1, exprEqb_sound_of_beq hbeq h.1.2, exprEqb_sound_of_beq hbeq h.2])
  | .ite _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [formEqb_sound_of_beq hbeq h.1.1, exprEqb_sound_of_beq hbeq h.1.2, exprEqb_sound_of_beq hbeq h.2])
  | .letBind _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .ofForm _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.ofForm (formEqb_sound_of_beq hbeq h))
  | .atomOp _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [beq_iff_eq.mp h.1, exprListEqb_sound_of_beq hbeq h.2])
  | .atomSetOp _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [beq_iff_eq.mp h.1, exprListEqb_sound_of_beq hbeq h.2])
  | .atomSetAgg _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [beq_iff_eq.mp h.1, exprEqb_sound_of_beq hbeq h.2])
  | .atomChoose _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, formEqb_sound_of_beq hbeq h.2])
  | .chooseKeyFree _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, formEqb_sound_of_beq hbeq h.2])
  | .fixSet _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [beq_iff_eq.mp h.1.1, exprEqb_sound_of_beq hbeq h.1.2, exprEqb_sound_of_beq hbeq h.2])
  | .iterRec _ _ _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [beq_iff_eq.mp h.1.1.1.1, exprEqb_sound_of_beq hbeq h.1.1.1.2, formEqb_sound_of_beq hbeq h.1.1.2, exprEqb_sound_of_beq hbeq h.1.2, exprEqb_sound_of_beq hbeq h.2])
  | .letRec _ _ _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [beq_iff_eq.mp h.1.1, exprEqb_sound_of_beq hbeq h.1.2, exprEqb_sound_of_beq hbeq h.2])
  | .recCall _, b, h => by unfold exprEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Expr.recCall (exprEqb_sound_of_beq hbeq h))

theorem exprListEqb_sound_of_beq {d : Nat} {V : Type} [DecidableEq V] (hbeq : ∀ {a b : V}, (a == b) = true → a = b) :
    ∀ {a b : List (Expr d V)}, exprListEqb a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [exprListEqb, Bool.and_eq_true] at h
    rw [exprEqb_sound_of_beq hbeq h.1, exprListEqb_sound_of_beq hbeq h.2]
  | [], _ :: _, h => by simp [exprListEqb] at h
  | _ :: _, [], h => by simp [exprListEqb] at h

theorem recFieldsEqb_sound_of_beq {d : Nat} {V : Type} [DecidableEq V] (hbeq : ∀ {a b : V}, (a == b) = true → a = b) :
    ∀ {a b : List (Nat × Expr d V)}, recFieldsEqb a b = true → a = b
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [recFieldsEqb, Bool.and_eq_true] at h
    rw [beq_iff_eq.mp h.1.1, exprEqb_sound_of_beq hbeq h.1.2, recFieldsEqb_sound_of_beq hbeq h.2]
  | [], _ :: _, h => by simp [recFieldsEqb] at h
  | _ :: _, [], h => by simp [recFieldsEqb] at h

theorem formEqb_sound_of_beq {d : Nat} {V : Type} [DecidableEq V] (hbeq : ∀ {a b : V}, (a == b) = true → a = b) :
    ∀ {a b : Form d V}, formEqb a b = true → a = b
  | .truth _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Form.truth (beq_iff_eq.mp h))
  | .ofExpr _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Form.ofExpr (exprEqb_sound_of_beq hbeq h))
  | .eq _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .mem _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, setPredEqb_sound_of_beq hbeq h.2])
  | .subsetEq _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, setPredEqb_sound_of_beq hbeq h.2])
  | .isFiniteSet _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Form.isFiniteSet (exprEqb_sound_of_beq hbeq h))
  | .isABag _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Form.isABag (exprEqb_sound_of_beq hbeq h))
  | .bagIn _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .sqSubseteq _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, exprEqb_sound_of_beq hbeq h.2])
  | .conj _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [formEqb_sound_of_beq hbeq h.1, formEqb_sound_of_beq hbeq h.2])
  | .disj _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [formEqb_sound_of_beq hbeq h.1, formEqb_sound_of_beq hbeq h.2])
  | .neg _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg Form.neg (formEqb_sound_of_beq hbeq h))
  | .impl _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [formEqb_sound_of_beq hbeq h.1, formEqb_sound_of_beq hbeq h.2])
  | .iff _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [formEqb_sound_of_beq hbeq h.1, formEqb_sound_of_beq hbeq h.2])
  | .ite _ _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [formEqb_sound_of_beq hbeq h.1.1, formEqb_sound_of_beq hbeq h.1.2, formEqb_sound_of_beq hbeq h.2])
  | .letBind _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [exprEqb_sound_of_beq hbeq h.1, formEqb_sound_of_beq hbeq h.2])
  | .all _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [setPredEqb_sound_of_beq hbeq h.1, formEqb_sound_of_beq hbeq h.2])
  | .some _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [setPredEqb_sound_of_beq hbeq h.1, formEqb_sound_of_beq hbeq h.2])
  | .atomRel _ _, b, h => by unfold formEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [beq_iff_eq.mp h.1, exprListEqb_sound_of_beq hbeq h.2])

theorem setPredEqb_sound_of_beq {d : Nat} {V : Type} [DecidableEq V] (hbeq : ∀ {a b : V}, (a == b) = true → a = b) :
    ∀ {a b : SetPred d V}, setPredEqb a b = true → a = b
  | .expr _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg SetPred.expr (exprEqb_sound_of_beq hbeq h))
  | .atomPred _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg SetPred.atomPred (beq_iff_eq.mp h))
  | .group _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg SetPred.group (maskEqb_sound h))
  | .enum _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg SetPred.enum (exprListEqb_sound_of_beq hbeq h))
  | .cup _ _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [setPredEqb_sound_of_beq hbeq h.1, setPredEqb_sound_of_beq hbeq h.2])
  | .cap _ _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [setPredEqb_sound_of_beq hbeq h.1, setPredEqb_sound_of_beq hbeq h.2])
  | .diff _ _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [setPredEqb_sound_of_beq hbeq h.1, setPredEqb_sound_of_beq hbeq h.2])
  | .subset _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg SetPred.subset (setPredEqb_sound_of_beq hbeq h))
  | .seq _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg SetPred.seq (setPredEqb_sound_of_beq hbeq h))
  | .times _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg SetPred.times (setPredListEqb_sound_of_beq hbeq h))
  | .fnSet _ _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [setPredEqb_sound_of_beq hbeq h.1, setPredEqb_sound_of_beq hbeq h.2])
  | .recSet _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (exact congrArg SetPred.recSet (recSetFieldsEqb_sound_of_beq hbeq h))
  | .filter _ _, b, h => by unfold setPredEqb at h; split at h <;> first | exact Bool.noConfusion h | (simp only [Bool.and_eq_true] at h; rw [setPredEqb_sound_of_beq hbeq h.1, formEqb_sound_of_beq hbeq h.2])

theorem setPredListEqb_sound_of_beq {d : Nat} {V : Type} [DecidableEq V] (hbeq : ∀ {a b : V}, (a == b) = true → a = b) :
    ∀ {a b : List (SetPred d V)}, setPredListEqb a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [setPredListEqb, Bool.and_eq_true] at h
    rw [setPredEqb_sound_of_beq hbeq h.1, setPredListEqb_sound_of_beq hbeq h.2]
  | [], _ :: _, h => by simp [setPredListEqb] at h
  | _ :: _, [], h => by simp [setPredListEqb] at h

theorem recSetFieldsEqb_sound_of_beq {d : Nat} {V : Type} [DecidableEq V] (hbeq : ∀ {a b : V}, (a == b) = true → a = b) :
    ∀ {a b : List (Nat × SetPred d V)}, recSetFieldsEqb a b = true → a = b
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [recSetFieldsEqb, Bool.and_eq_true] at h
    rw [beq_iff_eq.mp h.1.1, setPredEqb_sound_of_beq hbeq h.1.2, recSetFieldsEqb_sound_of_beq hbeq h.2]
  | [], _ :: _, h => by simp [recSetFieldsEqb] at h
  | _ :: _, [], h => by simp [recSetFieldsEqb] at h
end


theorem instBEq_ext_eq2 {V : Type} {c : Nat} [DecidableEq V] :
    @instBEqOfDecidableEq (ExtVar V c) inferInstance =
    @Sum.instBEq V (Fin c) inferInstance inferInstance := by
  apply congrArg BEq.mk
  funext a b
  cases a <;> cases b <;> simp [Sum.instBEq.beq] <;> rfl

theorem exprEqb_ext_sound {d : Nat} {V : Type} {c : Nat} [DecidableEq V]
    (hV : ∀ {a b : V}, (a == b) = true → a = b)
    {a b : Expr d (ExtVar V c)} (h : exprEqb a b = true) : a = b := by
  have h' : @exprEqb d (ExtVar V c)
      (@instBEqOfDecidableEq (ExtVar V c) inferInstance) a b = true := by
    rw [instBEq_ext_eq2]
    exact h
  exact @exprEqb_sound d (ExtVar V c) inferInstance a b h'

theorem keyV_inj {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] {g : Fin d}
    {k1 k2 : Fin (sizes g)} :
    (Val.key (A := A) ⟨g, k1⟩ : Val sizes A) = Val.key ⟨g, k2⟩ → k1 = k2 := by
  intro h
  have hk := Val.key_inj h
  cases hk
  rfl

theorem update_same_value {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {f k v : Val sizes A} (hsv : Val.isSingleValuedFn f) (hm : Val.mapsTo f k v) :
    Val.update f k v = f := by
  apply Val.fn_ext_total (Val.isSingleValuedFn_update hsv k v) hsv
  · exact Val.domain_update hsv.1 k v
  · intro k' _
    by_cases hk : k' = k
    · subst hk
      have hdom : Val.mem k' (Val.domain f) := (Val.mem_domain_iff hsv.1 k').mpr ⟨v, hm⟩
      rw [Val.apply_update_eq hsv hdom v, Val.apply_of_mapsTo hsv hm]
    · rw [Val.apply_update_ne hsv hk v]

theorem eval_except_val {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A)
    (base key rhs : Expr d V) {bv kv old val : Val sizes A}
    (hb : evalExprRec ops s t (fun _ => Val.err) env base = bv)
    (hk : evalExprRec ops s t (fun _ => Val.err) env key = kv)
    (hfn : bv.isFn)
    (hlk : bv.fnLookup kv = some old)
    (hr : evalExprRec ops s t (fun _ => Val.err) (push env old) rhs = val) :
    evalExpr ops s t env (.except base key rhs) =
      @ite _ (Val.isFn bv) (Classical.propDecidable _)
        (match Val.fnLookup bv kv with
         | some old => Val.update bv kv val
         | none => bv)
        Val.err := by
  unfold evalExpr
  simp only [evalExprRec]
  rw [hb, hk]
  simp only [hfn, hlk, ↓reduceIte, hr]

theorem eval_shiftExpr_push2 {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A)
    (key old : Val sizes A) (e : Expr d V) :
    evalExpr ops s t (push (push env key) old) (shiftExpr 2 e) = evalExpr ops s t env e := by
  unfold shiftExpr evalExpr
  apply shiftExprAux_eval ops s t (fun _ => Val.err) 2 0 env (push (push env key) old)
  · intro i
    simp only [Nat.not_lt_zero, ↓reduceIte]
    have hi : i + 2 = (i + 1) + 1 := by omega
    rw [hi]
    simp only [push]


theorem init_tbl_props {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (hbeqV : ∀ {a b : V}, (a == b) = true → a = b)
    (s : State V sizes A) (env : Env sizes A) (e : Expr d (ExtVar V consts.length))
    (hs : s m.sp.tblVar = evalExpr m.sem.ops (m.liftS s) (m.liftS s) env e)
    (h : isTblInitExpr m.sp.gAlloc m.sp.emptyAtom e = true) :
    m.tblTotal s ∧ ∀ k : Fin (sizes m.sp.gAlloc), m.tblEntry s k = m.emptyV := by
  unfold isTblInitExpr at h
  have heq := exprEqb_ext_sound hbeqV h
  have heval : s m.sp.tblVar =
      Val.fnConstruct (Val.groupSet (singleMask m.sp.gAlloc))
        (fun _ => Val.atom (m.sem.ops.atomVal m.sp.emptyAtom)) := by
    rw [hs, heq]
    exact evalExpr_fnConstruct_groupSet_atom m.sem.ops (m.liftS s) (m.liftS s) env
      m.sp.gAlloc m.sp.emptyAtom
  constructor
  · refine ⟨?_, ?_⟩
    · rw [heval]
      exact val_fnConstruct_groupSet_singleValued_gen m.sp.gAlloc
        (fun _ => Val.atom (m.sem.ops.atomVal m.sp.emptyAtom))
    · rw [heval]
      exact val_domain_fnConstruct_groupSet_gen m.sp.gAlloc
        (fun _ => Val.atom (m.sem.ops.atomVal m.sp.emptyAtom))
  · intro k
    unfold Model.tblEntry Model.emptyV
    rw [heval]
    exact val_fnConstruct_groupSet_apply_gen m.sp.gAlloc
      (fun _ => Val.atom (m.sem.ops.atomVal m.sp.emptyAtom)) k

theorem init_map_none_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (hbeqV : ∀ {a b : V}, (a == b) = true → a = b)
    (md : MapDefaultSpec d V) (e : Expr d (ExtVar V consts.length))
    (hout : md.outerSort = none)
    (h : isMapDefaultInitExpr m.sp.gAlloc md e = true)
    (s0 t0 : State (ExtVar V consts.length) sizes A) (env : Env sizes A) :
    evalExpr m.sem.ops s0 t0 env e =
      Val.fnConstruct (Val.groupSet (singleMask m.sp.gAlloc))
        (fun _ => Val.atom (m.sem.ops.atomVal md.defaultAtom)) := by
  simp only [isMapDefaultInitExpr, hout] at h
  have heq := exprEqb_ext_sound hbeqV h
  rw [heq]
  exact evalExpr_fnConstruct_groupSet_atom m.sem.ops s0 t0 env m.sp.gAlloc md.defaultAtom

theorem init_map_some_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (hbeqV : ∀ {a b : V}, (a == b) = true → a = b)
    (md : MapDefaultSpec d V) (e : Expr d (ExtVar V consts.length)) (gO : Fin d)
    (hout : md.outerSort = some gO)
    (h : isMapDefaultInitExpr m.sp.gAlloc md e = true)
    (s0 t0 : State (ExtVar V consts.length) sizes A) (env : Env sizes A) :
    evalExpr m.sem.ops s0 t0 env e =
      Val.fnConstruct (Val.groupSet (singleMask gO))
        (fun _ => Val.fnConstruct (Val.groupSet (singleMask m.sp.gAlloc))
          (fun _ => Val.atom (m.sem.ops.atomVal md.defaultAtom))) := by
  simp only [isMapDefaultInitExpr, hout] at h
  have heq := exprEqb_ext_sound hbeqV h
  rw [heq]
  exact evalExpr_fnConstruct_groupSet_nested_atom m.sem.ops s0 t0 env gO m.sp.gAlloc md.defaultAtom

theorem init_elem_none_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (hbeqV : ∀ {a b : V}, (a == b) = true → a = b)
    (ef : ElemFixedSpec d V) (e : Expr d (ExtVar V consts.length))
    (hout : ef.outerSort = none)
    (h : isElemFixedInitExpr ef e = true)
    (s0 t0 : State (ExtVar V consts.length) sizes A) (env : Env sizes A) :
    evalExpr m.sem.ops s0 t0 env e = Val.set [] := by
  simp only [isElemFixedInitExpr, hout] at h
  have heq := exprEqb_ext_sound hbeqV h
  rw [heq]
  exact evalExpr_setEnum_nil' m.sem.ops s0 t0 env

theorem init_elem_some_eval {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (hbeqV : ∀ {a b : V}, (a == b) = true → a = b)
    (ef : ElemFixedSpec d V) (e : Expr d (ExtVar V consts.length)) (gO : Fin d)
    (hout : ef.outerSort = some gO)
    (h : isElemFixedInitExpr ef e = true)
    (s0 t0 : State (ExtVar V consts.length) sizes A) (env : Env sizes A) :
    evalExpr m.sem.ops s0 t0 env e =
      Val.fnConstruct (Val.groupSet (singleMask gO)) (fun _ => (Val.set [] : Val sizes A)) := by
  simp only [isElemFixedInitExpr, hout] at h
  have heq := exprEqb_ext_sound hbeqV h
  rw [heq]
  exact evalExpr_fnConstruct_groupSet_setEnum_nil m.sem.ops s0 t0 env gO

theorem init_md_props {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (hbeqV : ∀ {a b : V}, (a == b) = true → a = b)
    (md : MapDefaultSpec d V) (e : Expr d (ExtVar V consts.length))
    (h : isMapDefaultInitExpr m.sp.gAlloc md e = true)
    (s : State V sizes A) (env : Env sizes A)
    (hs : s md.var = evalExpr m.sem.ops (m.liftS s) (m.liftS s) env e) :
    m.mdTotal s md ∧ ∀ k : Fin (sizes m.sp.gAlloc), m.mdAtKey s md k := by
  cases hout : md.outerSort with
  | none =>
    have heval := init_map_none_eval m hbeqV md e hout h (m.liftS s) (m.liftS s) env
    have hval : s md.var = Val.fnConstruct (Val.groupSet (singleMask m.sp.gAlloc))
        (fun _ => Val.atom (m.sem.ops.atomVal md.defaultAtom)) := by rw [hs, heval]
    constructor
    · unfold Model.mdTotal
      rw [hout]
      constructor
      · rw [hval]
        exact val_fnConstruct_groupSet_singleValued_gen m.sp.gAlloc
          (fun _ => Val.atom (m.sem.ops.atomVal md.defaultAtom))
      · rw [hval]
        exact val_domain_fnConstruct_groupSet_gen m.sp.gAlloc
          (fun _ => Val.atom (m.sem.ops.atomVal md.defaultAtom))
    · intro k
      unfold Model.mdAtKey
      rw [hout]
      rw [hval]
      rw [val_fnConstruct_groupSet_apply_gen m.sp.gAlloc
          (fun _ => Val.atom (m.sem.ops.atomVal md.defaultAtom)) k]
      rfl
  | some gO =>
    have heval := init_map_some_eval m hbeqV md e gO hout h (m.liftS s) (m.liftS s) env
    have hval : s md.var = Val.fnConstruct (Val.groupSet (singleMask gO))
        (fun _ => Val.fnConstruct (Val.groupSet (singleMask m.sp.gAlloc))
          (fun _ => Val.atom (m.sem.ops.atomVal md.defaultAtom))) := by rw [hs, heval]
    constructor
    · unfold Model.mdTotal
      rw [hout]
      refine ⟨?_, ?_, ?_⟩
      · rw [hval]
        exact val_fnConstruct_groupSet_singleValued_gen gO
          (fun _ => Val.fnConstruct (Val.groupSet (singleMask m.sp.gAlloc))
            (fun _ => Val.atom (m.sem.ops.atomVal md.defaultAtom)))
      · rw [hval]
        exact val_domain_fnConstruct_groupSet_gen gO _
      · intro o
        have happ := val_fnConstruct_groupSet_apply_gen gO
          (fun _ => Val.fnConstruct (Val.groupSet (singleMask m.sp.gAlloc))
            (fun _ => Val.atom (m.sem.ops.atomVal md.defaultAtom))) o
        constructor
        · rw [hval, happ]
          exact val_fnConstruct_groupSet_singleValued_gen m.sp.gAlloc
            (fun _ => Val.atom (m.sem.ops.atomVal md.defaultAtom))
        · rw [hval, happ]
          exact val_domain_fnConstruct_groupSet_gen m.sp.gAlloc _
    · intro k
      unfold Model.mdAtKey
      rw [hout]
      intro o
      have happ := val_fnConstruct_groupSet_apply_gen gO
        (fun _ => Val.fnConstruct (Val.groupSet (singleMask m.sp.gAlloc))
          (fun _ => Val.atom (m.sem.ops.atomVal md.defaultAtom))) o
      have happ2 := val_fnConstruct_groupSet_apply_gen m.sp.gAlloc
        (fun _ => Val.atom (m.sem.ops.atomVal md.defaultAtom)) k
      rw [hval]
      rw [happ]
      exact happ2


theorem init_ef_props {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (hbeqV : ∀ {a b : V}, (a == b) = true → a = b)
    (ef : ElemFixedSpec d V) (e : Expr d (ExtVar V consts.length))
    (h : isElemFixedInitExpr ef e = true)
    (s : State V sizes A) (env : Env sizes A)
    (hs : s ef.var = evalExpr m.sem.ops (m.liftS s) (m.liftS s) env e) :
    m.efTotal s ef ∧
      ∀ (a b : Fin (sizes m.sp.gAlloc)) (ha : m.tblEntry s a = m.emptyV)
        (hb : m.tblEntry s b = m.emptyV), m.efFixedAt s ef a b ha hb := by
  cases hout : ef.outerSort with
  | none =>
    have heval := init_elem_none_eval m hbeqV ef e hout h (m.liftS s) (m.liftS s) env
    have hval : s ef.var = Val.set [] := by rw [hs, heval]
    constructor
    · unfold Model.efTotal
      rw [hout, hval]
      exact Val.isSet_set []
    · intro a b ha hb
      unfold Model.efFixedAt
      rw [hout]
      refine ⟨?_, ?_⟩
      · rw [hval]; exact Val.isSet_set []
      · intro w hw
        rw [hval, Val.mem_set_iff] at hw
        cases hw
  | some gO =>
    have heval := init_elem_some_eval m hbeqV ef e gO hout h (m.liftS s) (m.liftS s) env
    have hval : s ef.var = Val.fnConstruct (Val.groupSet (singleMask gO)) (fun _ => (Val.set [] : Val sizes A)) := by
      rw [hs, heval]
    constructor
    · unfold Model.efTotal
      rw [hout]
      refine ⟨?_, ?_, ?_⟩
      · rw [hval]
        exact val_fnConstruct_groupSet_singleValued_gen gO (fun _ => (Val.set [] : Val sizes A))
      · rw [hval]
        exact val_domain_fnConstruct_groupSet_gen gO (fun _ => (Val.set [] : Val sizes A))
      · intro o
        have happ := val_fnConstruct_groupSet_apply_gen gO (fun _ => (Val.set [] : Val sizes A)) o
        rw [hval, happ]
        exact Val.isSet_set []
    · intro a b ha hb
      unfold Model.efFixedAt
      rw [hout]
      refine ⟨?_, ?_, ?_⟩
      · rw [hval]
        exact val_fnConstruct_groupSet_singleValued_gen gO (fun _ => (Val.set [] : Val sizes A))
      · rw [hval]
        exact val_domain_fnConstruct_groupSet_gen gO (fun _ => (Val.set [] : Val sizes A))
      · intro o
        have happ := val_fnConstruct_groupSet_apply_gen gO (fun _ => (Val.set [] : Val sizes A)) o
        constructor
        · rw [hval, happ]
          exact Val.isSet_set []
        · intro w hw
          have hst : Val.apply (s ef.var) (Val.key ⟨gO, o⟩) = (Val.set [] : Val sizes A) := by
            rw [hval, happ]
          rw [hst, Val.mem_set_iff] at hw
          cases hw


theorem rename_init_tbl {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (s : State V sizes A) (p : GroupPerm sizes)
    (heval : s m.sp.tblVar = Val.fnConstruct (Val.groupSet (singleMask m.sp.gAlloc))
      (fun _ => Val.atom (m.sem.ops.atomVal m.sp.emptyAtom))) :
    renameVal p (s m.sp.tblVar) = s m.sp.tblVar := by
  rw [heval]
  exact rename_fnConstruct_groupSet_const p m.sp.gAlloc (m.sem.ops.atomVal m.sp.emptyAtom)

theorem rename_init_md {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (md : MapDefaultSpec d V) (s : State V sizes A) (p : GroupPerm sizes)
    (hbeqV : ∀ {a b : V}, (a == b) = true → a = b)
    (e : Expr d (ExtVar V consts.length)) (env : Env sizes A)
    (heval : s md.var = evalExpr m.sem.ops (m.liftS s) (m.liftS s) env e)
    (h : isMapDefaultInitExpr m.sp.gAlloc md e = true) :
    renameVal p (s md.var) = s md.var := by
  cases hout : md.outerSort with
  | none =>
    have hval : s md.var = Val.fnConstruct (Val.groupSet (singleMask m.sp.gAlloc))
        (fun _ => Val.atom (m.sem.ops.atomVal md.defaultAtom)) := by
      rw [heval]
      exact init_map_none_eval m hbeqV md e hout h (m.liftS s) (m.liftS s) env
    rw [hval]
    exact rename_fnConstruct_groupSet_const p m.sp.gAlloc (m.sem.ops.atomVal md.defaultAtom)
  | some gO =>
    have hval : s md.var = Val.fnConstruct (Val.groupSet (singleMask gO))
        (fun _ => Val.fnConstruct (Val.groupSet (singleMask m.sp.gAlloc))
          (fun _ => Val.atom (m.sem.ops.atomVal md.defaultAtom))) := by
      rw [heval]
      exact init_map_some_eval m hbeqV md e gO hout h (m.liftS s) (m.liftS s) env
    have hf : renameVal p (Val.fnConstruct (Val.groupSet (singleMask m.sp.gAlloc))
        (fun _ => Val.atom (m.sem.ops.atomVal md.defaultAtom))) =
        Val.fnConstruct (Val.groupSet (singleMask m.sp.gAlloc))
          (fun _ => Val.atom (m.sem.ops.atomVal md.defaultAtom)) :=
      rename_fnConstruct_groupSet_const p m.sp.gAlloc (m.sem.ops.atomVal md.defaultAtom)
    rw [hval]
    exact rename_fnConstruct_groupSet_const_fun p gO _ hf

theorem rename_init_ef {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (ef : ElemFixedSpec d V) (s : State V sizes A) (p : GroupPerm sizes)
    (hbeqV : ∀ {a b : V}, (a == b) = true → a = b)
    (e : Expr d (ExtVar V consts.length)) (env : Env sizes A)
    (heval : s ef.var = evalExpr m.sem.ops (m.liftS s) (m.liftS s) env e)
    (h : isElemFixedInitExpr ef e = true) :
    renameVal p (s ef.var) = s ef.var := by
  cases hout : ef.outerSort with
  | none =>
    have hval : s ef.var = Val.set [] := by
      rw [heval]
      exact init_elem_none_eval m hbeqV ef e hout h (m.liftS s) (m.liftS s) env
    rw [hval]
    simp [Val.rename_set]
  | some gO =>
    have hval : s ef.var = Val.fnConstruct (Val.groupSet (singleMask gO))
        (fun _ => (Val.set [] : Val sizes A)) := by
      rw [heval]
      exact init_elem_some_eval m hbeqV ef e gO hout h (m.liftS s) (m.liftS s) env
    have hf : renameVal p (Val.set [] : Val sizes A) = Val.set [] := by simp [Val.rename_set]
    rw [hval]
    exact rename_fnConstruct_groupSet_const_fun p gO _ hf

theorem rename_init_last {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (s : State V sizes A) (p : GroupPerm sizes) (lv : V) (emptyKey : Nat)
    (hbeqV : ∀ {a b : V}, (a == b) = true → a = b)
    (e : Expr d (ExtVar V consts.length)) (env : Env sizes A)
    (heval : s lv = evalExpr m.sem.ops (m.liftS s) (m.liftS s) env e)
    (h : exprEqb e (Expr.atom emptyKey) = true) :
    renameVal p (s lv) = s lv := by
  have heq := exprEqb_ext_sound hbeqV h
  have hval : s lv = Val.atom (m.sem.ops.atomVal emptyKey) := by
    rw [heval, heq]; rfl
  rw [hval, Val.rename_atom]

private theorem eq_of_beq_outer {d : Nat} {a b : Option (Fin d)} (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h

private theorem eq_of_beq_nat {a b : Nat} (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h

theorem init_witnessSound {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (hbeqV : ∀ {a b : V}, (a == b) = true → a = b)
    (ib : InitBranch d consts.length V)
    (s : State V sizes A) (env : Env sizes A)
    (hmapInit : ∀ x : MapDefaultSpec d V, x ∈ m.sp.mapDefaults →
      isMapDefaultInitExpr m.sp.gAlloc x (ib.inits x.var) = true)
    (hefInit : ∀ x : ElemFixedSpec d V, x ∈ m.sp.elemFixedVars →
      isElemFixedInitExpr x (ib.inits x.var) = true)
    (hvarsEq : ∀ v : V, s v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) env (ib.inits v))
    (hwit : (m.sp.witnessSources.all fun ws =>
      match ws with
      | WitnessSource.mapSource v outer _ sent =>
          (m.sp.retained v &&
              match outer with
              | none => true
              | some gO => decide (sizes gO > 0)) &&
            m.sp.mapDefaults.any fun md =>
              md.var == v && md.outerSort == outer && md.defaultAtom == sent
      | WitnessSource.setSource v outer _ _ =>
          (m.sp.retained v &&
              match outer with
              | none => true
              | some gO => decide (sizes gO > 0)) &&
            m.sp.elemFixedVars.any fun ef => ef.var == v && ef.outerSort == outer) = true) :
    m.witnessSound s := by
  intro ws hmem
  have hws := (List.all_eq_true.mp hwit) ws hmem
  cases ws with
  | mapSource v outer vp sent =>
    dsimp only
    simp only [Bool.and_eq_true] at hws
    rcases hws with ⟨hret, hany⟩
    cases hout : outer with
    | none =>
      obtain ⟨md, hmdmem, hmdcond⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, and_assoc] at hmdcond
      obtain ⟨hvar, _hout, hsent⟩ := hmdcond
      have hvarEq : md.var = v := hbeqV hvar
      have houtMd : md.outerSort = none := (eq_of_beq_outer _hout).trans hout
      have hsentEq : md.defaultAtom = sent := eq_of_beq_nat hsent
      have hmdinit := hmapInit md hmdmem
      have hmdprops := init_md_props m hbeqV md (ib.inits md.var) hmdinit s env (hvarsEq md.var)
      have hmdAt := hmdprops.2
      unfold Model.witnessMapSound
      dsimp only
      intro k
      intro hne
      have hstate : s v = s md.var := by rw [← hvarEq]
      have heq : Val.apply (s v) (Val.key ⟨m.sp.gAlloc, k⟩) = m.mapDefaultAtom md := by
        rw [hstate]
        have h' := hmdAt k
        unfold Model.mdAtKey at h'
        rw [houtMd] at h'
        exact h'
      have hvalEq : m.mapDefaultAtom md = Val.atom (m.sem.ops.atomVal sent) := by
        unfold Model.mapDefaultAtom
        rw [hsentEq]
      have hentry : Val.apply (s v) (Val.key ⟨m.sp.gAlloc, k⟩) = Val.atom (m.sem.ops.atomVal sent) := by
        rw [heq, hvalEq]
      have hne' : Val.apply (s v) (Val.key ⟨m.sp.gAlloc, k⟩) ≠ Val.atom (m.sem.ops.atomVal sent) := by
        simpa [Model.mapEntryFlat] using hne
      exact absurd hentry hne'
    | some gO =>
      obtain ⟨md, hmdmem, hmdcond⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, and_assoc] at hmdcond
      obtain ⟨hvar, houtEq, hsent⟩ := hmdcond
      have hvarEq : md.var = v := hbeqV hvar
      have houtMd : md.outerSort = some gO := (eq_of_beq_outer houtEq).trans hout
      have hsentEq : md.defaultAtom = sent := eq_of_beq_nat hsent
      have hmdinit := hmapInit md hmdmem
      have hmdprops := init_md_props m hbeqV md (ib.inits md.var) hmdinit s env (hvarsEq md.var)
      have hmdAt := hmdprops.2
      unfold Model.witnessMapSound
      dsimp only
      intro o k
      intro hne
      have hstate : s v = s md.var := by rw [← hvarEq]
      have heq : Val.apply (Val.apply (s v) (Val.key ⟨gO, o⟩)) (Val.key ⟨m.sp.gAlloc, k⟩) =
          m.mapDefaultAtom md := by
        rw [hstate]
        have h' := hmdAt k
        unfold Model.mdAtKey at h'
        rw [houtMd] at h'
        exact h' o
      have hvalEq : m.mapDefaultAtom md = Val.atom (m.sem.ops.atomVal sent) := by
        unfold Model.mapDefaultAtom
        rw [hsentEq]
      have hentry : Val.apply (Val.apply (s v) (Val.key ⟨gO, o⟩)) (Val.key ⟨m.sp.gAlloc, k⟩) =
          Val.atom (m.sem.ops.atomVal sent) := by
        rw [heq, hvalEq]
      have hne' : Val.apply (Val.apply (s v) (Val.key ⟨gO, o⟩)) (Val.key ⟨m.sp.gAlloc, k⟩) ≠
          Val.atom (m.sem.ops.atomVal sent) := by
        simpa [Model.mapEntryOuter] using hne
      exact absurd hentry hne'
  | setSource v outer kp vp =>
    dsimp only
    simp only [Bool.and_eq_true] at hws
    rcases hws with ⟨hret, hany⟩
    cases hout : outer with
    | none =>
      obtain ⟨ef, hefmem, hefcond⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true] at hefcond
      obtain ⟨hvar, houtOuter⟩ := hefcond
      have hvarEq : ef.var = v := hbeqV hvar
      have hefinit := hefInit ef hefmem
      have heval : s v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) env (ib.inits ef.var) := by
        rw [← hvarEq]; exact hvarsEq ef.var
      have houtEf : ef.outerSort = none := (eq_of_beq_outer houtOuter).trans hout
      have hval : s v = Val.set [] := by
        rw [heval]
        exact init_elem_none_eval m hbeqV ef (ib.inits ef.var) houtEf hefinit
          (m.liftS s) (m.liftS s) env
      unfold Model.witnessSetSoundFlat
      intro w hw k _hk
      rw [hval, Val.mem_set_iff] at hw
      cases hw
    | some gO =>
      obtain ⟨ef, hefmem, hefcond⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true] at hefcond
      obtain ⟨hvar, houtEq⟩ := hefcond
      have hvarEq : ef.var = v := hbeqV hvar
      have houtEf : ef.outerSort = some gO := (eq_of_beq_outer houtEq).trans hout
      have hefinit := hefInit ef hefmem
      have heval : s v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) env (ib.inits ef.var) := by
        rw [← hvarEq]; exact hvarsEq ef.var
      have hval : s v = Val.fnConstruct (Val.groupSet (singleMask gO))
          (fun _ => (Val.set [] : Val sizes A)) := by
        rw [heval]
        exact init_elem_some_eval m hbeqV ef (ib.inits ef.var) gO houtEf hefinit
          (m.liftS s) (m.liftS s) env
      unfold Model.witnessSetSoundOuter
      intro o w hw k _hk
      have happ := val_fnConstruct_groupSet_apply_gen gO (fun _ => (Val.set [] : Val sizes A)) o
      have hst : Val.apply (s v) (Val.key ⟨gO, o⟩) = (Val.set [] : Val sizes A) := by
        rw [hval, happ]
      rw [hst, Val.mem_set_iff] at hw
      cases hw

theorem init_witnessComplete {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (hbeqV : ∀ {a b : V}, (a == b) = true → a = b)
    (ib : InitBranch d consts.length V) (s : State V sizes A) (env : Env sizes A)
    (hvarsEq : ∀ v : V, s v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) env (ib.inits v))
    (htblInit : isTblInitExpr m.sp.gAlloc m.sp.emptyAtom (ib.inits m.sp.tblVar) = true) :
    m.witnessComplete s := by
  have htbl := (init_tbl_props m hbeqV s env (ib.inits m.sp.tblVar)
    (hvarsEq m.sp.tblVar) htblInit).2
  intro k hk
  have hempty : m.tblEntry s k = m.emptyV := htbl k
  exact False.elim (hk hempty)


theorem init_valid_branch {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (hbeqV : ∀ {a b : V}, (a == b) = true → a = b)
    (ib : InitBranch d consts.length V)
    (s : State V sizes A)
    (hrel : m.InitBranchRel s ib)
    (hcat : ∀ v : V, v ∈ m.allVars →
      v = m.sp.tblVar ∨
      (∃ lv ek, m.sp.lastVar = some (lv, ek) ∧ v = lv) ∨
      (∃ md ∈ m.sp.mapDefaults, md.var = v) ∨
      (∃ ef ∈ m.sp.elemFixedVars, ef.var = v))
    (htblInit : isTblInitExpr m.sp.gAlloc m.sp.emptyAtom (ib.inits m.sp.tblVar) = true)
    (hlastInit : (match m.sp.lastVar with
      | none => true
      | some (lv, emptyKey) => exprEqb (ib.inits lv) (Expr.atom emptyKey)) = true)
    (hmapInit : ∀ x : MapDefaultSpec d V, x ∈ m.sp.mapDefaults →
      isMapDefaultInitExpr m.sp.gAlloc x (ib.inits x.var) = true)
    (hefInit : ∀ x : ElemFixedSpec d V, x ∈ m.sp.elemFixedVars →
      isElemFixedInitExpr x (ib.inits x.var) = true)
    (hwit : m.omitTbl → (m.sp.witnessSources.all fun ws =>
      match ws with
      | WitnessSource.mapSource v outer _ sent =>
          (m.sp.retained v &&
              match outer with
              | none => true
              | some gO => decide (sizes gO > 0)) &&
            m.sp.mapDefaults.any fun md =>
              md.var == v && md.outerSort == outer && md.defaultAtom == sent
      | WitnessSource.setSource v outer _ _ =>
          (m.sp.retained v &&
              match outer with
              | none => true
              | some gO => decide (sizes gO > 0)) &&
            m.sp.elemFixedVars.any fun ef => ef.var == v && ef.outerSort == outer) = true) :
    m.valid s := by
  rcases hrel with ⟨env, hbounds, hguard, hvarsEq⟩
  have htbl := init_tbl_props m hbeqV s env (ib.inits m.sp.tblVar) (hvarsEq m.sp.tblVar) htblInit
  have hvalTbl : s m.sp.tblVar =
      Val.fnConstruct (Val.groupSet (singleMask m.sp.gAlloc))
        (fun _ => Val.atom (m.sem.ops.atomVal m.sp.emptyAtom)) := by
    unfold isTblInitExpr at htblInit
    have heq := exprEqb_ext_sound hbeqV htblInit
    rw [hvarsEq m.sp.tblVar, heq]
    exact evalExpr_fnConstruct_groupSet_atom m.sem.ops (m.liftS s) (m.liftS s) env
      m.sp.gAlloc m.sp.emptyAtom
  refine ⟨htbl.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k1 k2 hne _heq
    exact absurd (htbl.2 k1) hne
  · intro a b ha hb v
    rcases hcat v (m.completeVars v) with hv | ⟨lv, ek, hlast, hv⟩ | ⟨md, hmdmem, hv⟩ | ⟨ef, hefmem, hv⟩
    · subst v
      exact rename_init_tbl m s (swapPerm m.sp.gAlloc a b) hvalTbl
    · subst v
      rw [hlast] at hlastInit
      exact rename_init_last m s (swapPerm m.sp.gAlloc a b) lv ek hbeqV
        (ib.inits lv) env (hvarsEq lv) hlastInit
    · subst v
      exact rename_init_md m md s (swapPerm m.sp.gAlloc a b) hbeqV (ib.inits md.var) env
        (hvarsEq md.var) (hmapInit md hmdmem)
    · subst v
      exact rename_init_ef m ef s (swapPerm m.sp.gAlloc a b) hbeqV (ib.inits ef.var) env
        (hvarsEq ef.var) (hefInit ef hefmem)
  · intro md hmdmem
    have hmdp := init_md_props m hbeqV md (ib.inits md.var) (hmapInit md hmdmem) s env (hvarsEq md.var)
    exact ⟨hmdp.1, fun k _hk => hmdp.2 k⟩
  · intro ef hefmem
    exact init_ef_props m hbeqV ef (ib.inits ef.var) (hefInit ef hefmem) s env (hvarsEq ef.var)
  · unfold Model.lastValid
    cases hlast : m.sp.lastVar with
    | none => trivial
    | some pair =>
      rcases pair with ⟨lv, ek⟩
      rw [hlast] at hlastInit
      left
      have heq := exprEqb_ext_sound hbeqV hlastInit
      rw [hvarsEq lv, heq]
      rfl
  · intro h
    exact init_witnessSound m hbeqV ib s env hmapInit hefInit hvarsEq (hwit h)
  · intro _h
    exact init_witnessComplete m hbeqV ib s env hvarsEq htblInit


theorem initial_valid_pre {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (hbeqV : ∀ {a b : V}, (a == b) = true → a = b)
    (hcat : ∀ v : V, v ∈ m.allVars →
      v = m.sp.tblVar ∨
      (∃ lv ek, m.sp.lastVar = some (lv, ek) ∧ v = lv) ∨
      (∃ md ∈ m.sp.mapDefaults, md.var = v) ∨
      (∃ ef ∈ m.sp.elemFixedVars, ef.var = v))
    (s : State V sizes A) (hi : m.rawConcrete.initial s) : m.valid s := by
  rcases hi with ⟨ib, hibmem, hrel⟩
  have h := m.hcheck
  unfold checkModel at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hA, hmdOuter⟩, hefOuter⟩, hvars⟩, hwit⟩, hinit⟩, hstep⟩, hlast⟩
  rcases hA with ⟨hconsts, hsizes⟩
  have hc := hinit ib hibmem
  rcases hc with ⟨⟨⟨⟨⟨⟨hbounds, hguard⟩, hvarsExpr⟩, htblInit⟩, hlastInit⟩, hmapInit⟩, hefInit⟩
  have homitToWit : m.omitTbl → (m.sp.witnessSources.all fun ws =>
      match ws with
      | WitnessSource.mapSource v outer _ sent =>
          (m.sp.retained v &&
              match outer with
              | none => true
              | some gO => decide (sizes gO > 0)) &&
            m.sp.mapDefaults.any fun md =>
              md.var == v && md.outerSort == outer && md.defaultAtom == sent
      | WitnessSource.setSource v outer _ _ =>
          (m.sp.retained v &&
              match outer with
              | none => true
              | some gO => decide (sizes gO > 0)) &&
            m.sp.elemFixedVars.any fun ef => ef.var == v && ef.outerSort == outer) = true := by
    intro homit
    have hret : m.sp.retained m.sp.tblVar = false := homit
    have hw := hwit
    simp only [Bool.not_not, hret, Bool.false_or] at hw
    exact hw
  exact init_valid_branch m hbeqV ib s hrel hcat htblInit hlastInit hmapInit hefInit homitToWit


theorem categorized_of_bool {d : Nat} {sizes : Fin d → Nat} {V : Type} [DecidableEq V]
    {consts : List (ConstVal sizes)} (sp : Spec d sizes V consts)
    (hbeqV : ∀ {a b : V}, (a == b) = true → a = b) (v : V)
    (h : (v == sp.tblVar ||
        (match sp.lastVar with
         | some (lv, _) => v == lv
         | none => false) ||
        sp.mapDefaults.any (fun md => md.var == v) ||
        sp.elemFixedVars.any (fun ef => ef.var == v)) = true) :
    v = sp.tblVar ∨
    (∃ lv ek, sp.lastVar = some (lv, ek) ∧ v = lv) ∨
    (∃ md ∈ sp.mapDefaults, md.var = v) ∨
    (∃ ef ∈ sp.elemFixedVars, ef.var = v) := by
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | hlast) | hmd) | hef
  · exact Or.inl (hbeqV h)
  · cases hlastRec : sp.lastVar with
    | none => simp [hlastRec] at hlast
    | some pair =>
      rcases pair with ⟨lv, ek⟩
      simp only [hlastRec] at hlast
      exact Or.inr (Or.inl ⟨lv, ek, rfl, hbeqV hlast⟩)
  · obtain ⟨md, hmdmem, hmdbeq⟩ := List.any_eq_true.mp hmd
    exact Or.inr (Or.inr (Or.inl ⟨md, hmdmem, hbeqV hmdbeq⟩))
  · obtain ⟨ef, hefmem, hefbeq⟩ := List.any_eq_true.mp hef
    exact Or.inr (Or.inr (Or.inr ⟨ef, hefmem, hbeqV hefbeq⟩))


namespace Model
variable {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
  {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)

theorem initial_valid (s : RawState (V := V) (sizes := sizes) (A := A))
    (hi : m.rawConcrete.initial s) : m.valid s := by
  have hcat : ∀ v : V, v ∈ m.allVars →
      v = m.sp.tblVar ∨
      (∃ lv ek, m.sp.lastVar = some (lv, ek) ∧ v = lv) ∨
      (∃ md ∈ m.sp.mapDefaults, md.var = v) ∨
      (∃ ef ∈ m.sp.elemFixedVars, ef.var = v) := by
    intro v hv
    have h := m.hcheck
    unfold checkModel at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hA, hmdOuter⟩, hefOuter⟩, hvars⟩, hwit⟩, hinit⟩, hstep⟩, hlast⟩
    have hvcond := hvars v hv
    exact categorized_of_bool m.sp (fun {a b} h => beq_iff_eq.mp h) v hvcond.2
  exact initial_valid_pre m (fun {a b} h => beq_iff_eq.mp h) hcat s hi
end Model


/-! ### Section 8 proofs: step-branch table update -/

theorem exprNeqAtom_sound_ext {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [DecidableEq V] [HasNatAtom A] {c : Nat}
    (sem : Semantics d sizes A) (s t : State (ExtVar V c) sizes A) (env : Env sizes A)
    (atomId : Nat) (guard : Form d (ExtVar V c)) (hg : evalForm sem.ops s t env guard)
    {e : Expr d (ExtVar V c)}
    (h : @exprNeqAtom d (ExtVar V c)
      (@Sum.instBEq V (Fin c) inferInstance inferInstance) atomId guard e = true) :
    evalExpr sem.ops s t env e ≠ Val.atom (sem.ops.atomVal atomId) := by
  rw [← instBEq_ext_eq2] at h
  exact @exprNeqAtom_sound d sizes (ExtVar V c) A inferInstance inferInstance sem s t env atomId guard hg e h

theorem step_some_tbl_update {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (s t : State V sizes A) (b : StepBranch d consts.length V)
    (vExpr : Expr d (ExtVar V consts.length))
    (hrel : m.StepBranchRel s t b) (halloc : b.allocVal = some vExpr)
    (hne : exprNeqAtom m.sp.emptyAtom b.preGuard vExpr = true)
    (hupdEq : exprEqb (b.updates m.sp.tblVar)
      (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr)) = true)
    (htotal : m.tblTotal s) :
    ∃ (envPre envUpd : Env sizes A) (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A),
      m.EvalBounds s b.bounds emptyEnv envPre ∧
      evalForm m.sem.ops (m.liftS s) (m.liftS s) envPre b.preGuard ∧
      vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr ∧
      vVal ≠ m.emptyV ∧
      allocKey m.sp.gAlloc m.sem.valRank (s m.sp.tblVar) m.emptyV vVal = some k ∧
      envUpd = push envPre (m.keyV k) ∧
      evalForm m.sem.ops (m.liftS s) (m.liftS s) envUpd b.postGuard ∧
      (∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (b.updates v)) ∧
      t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal := by
  unfold Model.StepBranchRel at hrel
  rcases hrel with ⟨envPre, envUpd, hbounds, hpre, ha, hpost, hupdFn⟩
  rw [halloc] at ha
  simp only at ha
  rcases ha with ⟨hvne, k, hkey, henvUpd⟩
  have hneVal : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr ≠
      Val.atom (m.sem.ops.atomVal m.sp.emptyAtom) := by
    exact exprNeqAtom_sound_ext m.sem (m.liftS s) (m.liftS s) envPre m.sp.emptyAtom
      b.preGuard hpre hne
  have hupdExpr : b.updates m.sp.tblVar =
      .except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr) :=
    exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hupdEq
  have htbl : t m.sp.tblVar = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd
      (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr)) := by
    rw [hupdFn m.sp.tblVar, hupdExpr]
  have hmemKey : Val.mem (m.keyV k) (Val.domain (s m.sp.tblVar)) := by
    rw [htotal.2]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
      ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩
  have hmaps : Val.mapsTo (s m.sp.tblVar) (m.keyV k)
      (Val.apply (s m.sp.tblVar) (m.keyV k)) :=
    Val.mapsTo_of_mem_domain htotal.1 hmemKey
  have hlk : Val.fnLookup (s m.sp.tblVar) (m.keyV k) =
      some (Val.apply (s m.sp.tblVar) (m.keyV k)) :=
    Val.fnLookup_unique hmaps (fun w hw => htotal.1.2 _ _ _ hw hmaps)
  have hbase : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err) envUpd
      (.var (.inl m.sp.tblVar)) = s m.sp.tblVar := by rfl
  have hkeyEval : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err) envUpd
      (.localVar 0) = m.keyV k := by
    rw [henvUpd]
    rfl
  have hshift : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      (push envUpd (Val.apply (s m.sp.tblVar) (m.keyV k))) (shiftExpr 2 vExpr) =
      evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr := by
    rw [henvUpd]
    exact eval_shiftExpr_push2 m.sem.ops (m.liftS s) (m.liftS s) envPre (m.keyV k)
      (Val.apply (s m.sp.tblVar) (m.keyV k)) vExpr
  have hexcept := eval_except_val m.sem.ops (m.liftS s) (m.liftS s) envUpd
    (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr)
    (bv := s m.sp.tblVar) (kv := m.keyV k)
    (old := Val.apply (s m.sp.tblVar) (m.keyV k))
    (val := evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    hbase hkeyEval htotal.1.1 hlk hshift
  refine ⟨envPre, envUpd, k, evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr,
    hbounds, hpre, rfl, ?_, hkey, henvUpd, hpost, hupdFn, ?_⟩
  · unfold Model.emptyV at *
    exact hneVal
  · rw [htbl, hexcept]
    simp only [htotal.1.1, hlk, ↓reduceIte]

theorem step_some_tbl_inv {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (s t : State V sizes A) (b : StepBranch d consts.length V)
    (vExpr : Expr d (ExtVar V consts.length))
    (hrel : m.StepBranchRel s t b) (halloc : b.allocVal = some vExpr)
    (hne : exprNeqAtom m.sp.emptyAtom b.preGuard vExpr = true)
    (hupdEq : exprEqb (b.updates m.sp.tblVar)
      (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr)) = true)
    (htotal : m.tblTotal s) (hinj : m.tblInj s) :
    m.tblTotal t ∧ m.tblInj t := by
  obtain ⟨envPre, envUpd, k, vVal, hbounds, hpre, hvdef, hvne, hkalloc, henv,
    hpost, hupdFn, htbl⟩ := step_some_tbl_update m s t b vExpr hrel halloc hne hupdEq htotal
  have htotalT : m.tblTotal t := by
    constructor
    · rw [htbl]
      exact Val.isSingleValuedFn_update htotal.1 (m.keyV k) vVal
    · rw [htbl]
      exact (Val.domain_update htotal.1.1 (m.keyV k) vVal).trans htotal.2
  have hmem : ∀ k' : Fin (sizes m.sp.gAlloc),
      Val.mem (m.keyV k') (Val.domain (s m.sp.tblVar)) := by
    intro k'
    rw [htotal.2]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k')).mpr
      ⟨⟨m.sp.gAlloc, k'⟩, by simp [singleMask], rfl⟩
  have happlyK : Val.apply (Val.update (s m.sp.tblVar) (m.keyV k) vVal) (m.keyV k) = vVal :=
    Val.apply_update_eq htotal.1 (hmem k) vVal
  have happlyNe : ∀ k', k' ≠ k →
      Val.apply (Val.update (s m.sp.tblVar) (m.keyV k) vVal) (m.keyV k') =
        Val.apply (s m.sp.tblVar) (m.keyV k') := by
    intro k' hk'
    exact Val.apply_update_ne htotal.1 (fun heq => hk' (keyV_inj heq)) vVal
  have hkeySpec := allocKey_spec m.sp.gAlloc m.sem.valRank (s m.sp.tblVar) m.emptyV vVal hkalloc
  have hkeySpec2 : Val.apply (s m.sp.tblVar) (m.keyV k) = vVal ∨
      ((∀ k' : Fin (sizes m.sp.gAlloc), Val.apply (s m.sp.tblVar) (m.keyV k') ≠ vVal) ∧
       Val.apply (s m.sp.tblVar) (m.keyV k) = m.emptyV) := hkeySpec
  simp only [Model.keyV] at happlyK happlyNe hkeySpec2
  have hinjT : m.tblInj t := by
    intro k1 k2 hne1 heq
    unfold Model.tblEntry at hne1 heq
    rw [htbl] at hne1 heq
    simp only [Model.keyV] at hne1 heq
    by_cases h1 : k1 = k
    · by_cases h2 : k2 = k
      · exact h1.trans h2.symm
      · have ha1 : Val.apply (Val.update (s m.sp.tblVar) (Val.key ⟨m.sp.gAlloc, k⟩) vVal)
            (Val.key ⟨m.sp.gAlloc, k1⟩) = vVal := by
          rw [h1]; exact happlyK
        have ha2 := happlyNe k2 h2
        rw [ha1] at hne1
        rw [ha1, ha2] at heq
        have hval_ne : vVal ≠ m.emptyV := hvne
        rcases hkeySpec2 with hhit | ⟨hmiss, _⟩
        · refine absurd (hinj k k2 ?_ (hhit.trans heq)) (fun hk => h2 hk.symm)
          change Val.apply (s m.sp.tblVar) (Val.key ⟨m.sp.gAlloc, k⟩) ≠ m.emptyV
          rw [hhit]; exact hval_ne
        · exact absurd heq.symm (hmiss k2)
    · by_cases h2 : k2 = k
      · have ha2 : Val.apply (Val.update (s m.sp.tblVar) (Val.key ⟨m.sp.gAlloc, k⟩) vVal)
            (Val.key ⟨m.sp.gAlloc, k2⟩) = vVal := by
          rw [h2]; exact happlyK
        have ha1 := happlyNe k1 h1
        rw [ha1] at hne1
        rw [ha1, ha2] at heq
        rcases hkeySpec2 with hhit | ⟨hmiss, _⟩
        · refine absurd (hinj k1 k ?_ (heq.trans hhit.symm)) h1
          change Val.apply (s m.sp.tblVar) (Val.key ⟨m.sp.gAlloc, k1⟩) ≠ m.emptyV
          exact hne1
        · exact absurd heq (hmiss k1)
      · have ha1 := happlyNe k1 h1
        have ha2 := happlyNe k2 h2
        rw [ha1] at hne1
        rw [ha1, ha2] at heq
        exact hinj k1 k2 hne1 heq
  exact ⟨htotalT, hinjT⟩

theorem step_none_tbl_update {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (s t : State V sizes A) (b : StepBranch d consts.length V)
    (hrel : m.StepBranchRel s t b) (halloc : b.allocVal = none)
    (hupdEq : exprEqb (b.updates m.sp.tblVar) (.var (.inl m.sp.tblVar)) = true) :
    ∃ (envPre envUpd : Env sizes A),
      m.EvalBounds s b.bounds emptyEnv envPre ∧
      evalForm m.sem.ops (m.liftS s) (m.liftS s) envPre b.preGuard ∧
      envUpd = envPre ∧
      evalForm m.sem.ops (m.liftS s) (m.liftS s) envUpd b.postGuard ∧
      (∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (b.updates v)) ∧
      t m.sp.tblVar = s m.sp.tblVar := by
  unfold Model.StepBranchRel at hrel
  rcases hrel with ⟨envPre, envUpd, hbounds, hpre, ha, hpost, hupdFn⟩
  rw [halloc] at ha
  simp only at ha
  have hupdExpr : b.updates m.sp.tblVar = .var (.inl m.sp.tblVar) :=
    exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hupdEq
  refine ⟨envPre, envUpd, hbounds, hpre, ha, hpost, hupdFn, ?_⟩
  rw [hupdFn m.sp.tblVar, hupdExpr]
  rfl


namespace Model
end Model


/-! ### Section 8 proofs: fixed-expression and lastVar preservation -/

theorem evalExpr_renameEnv_fixed {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (p : GroupPerm sizes) (st : State V sizes A) (env : Env sizes A)
    (hstate : renameState p st = st) (henv : renameEnv p env = env) (e : Expr d V) :
    renameVal p (evalExpr ops st st env e) = evalExpr ops st st env e := by
  have h := evalExpr_equivariant p ops st st env e
  rw [hstate, henv] at h
  exact h.symm

theorem step_lastValid {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V]
    {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)
    (s t : State V sizes A) (b : StepBranch d consts.length V)
    (hrel : m.StepBranchRel s t b)
    (hlast : (match m.sp.lastVar with
      | none => true
      | some (lv, _) => match b.allocVal with
        | none => exprEqb (b.updates lv) (.var (.inl lv))
        | some _ => exprEqb (b.updates lv) (.localVar 0)) = true)
    (hold : m.lastValid s) :
    m.lastValid t := by
  unfold Model.lastValid at hold ⊢
  cases hlv : m.sp.lastVar with
  | none => trivial
  | some pair =>
    rcases pair with ⟨lv, ek⟩
    rw [hlv] at hold hlast
    dsimp only at hold hlast
    dsimp only
    cases halloc : b.allocVal with
    | none =>
      simp only [halloc] at hlast
      unfold Model.StepBranchRel at hrel
      rcases hrel with ⟨envPre, envUpd, hbounds, hpre, ha, hpost, hupdFn⟩
      rw [halloc] at ha
      simp only at ha
      have hupdExpr : b.updates lv = .var (.inl lv) :=
        exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hlast
      have htv : t lv = s lv := by
        rw [hupdFn lv, hupdExpr, ha]
        rfl
      rw [htv]
      exact hold
    | some vExpr =>
      simp only [halloc] at hlast
      unfold Model.StepBranchRel at hrel
      rcases hrel with ⟨envPre, envUpd, hbounds, hpre, ha, hpost, hupdFn⟩
      rw [halloc] at ha
      simp only at ha
      rcases ha with ⟨hvne, k, hkey, henvUpd⟩
      have hupdExpr : b.updates lv = .localVar 0 :=
        exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hlast
      have htv : t lv = m.keyV k := by
        rw [hupdFn lv, hupdExpr, henvUpd]
        rfl
      rw [htv]
      exact Or.inr ⟨k, rfl⟩



theorem formContainsNeqAtom_sound_ext {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [DecidableEq V] [HasNatAtom A] {c : Nat}
    (sem : Semantics d sizes A) (s t : State (ExtVar V c) sizes A) (env : Env sizes A)
    (target : Expr d (ExtVar V c)) (atomId : Nat) {f : Form d (ExtVar V c)}
    (hc : @formContainsNeqAtom d (ExtVar V c)
      (@Sum.instBEq V (Fin c) inferInstance inferInstance) target atomId f = true)
    (hf : evalForm sem.ops s t env f) :
    evalExpr sem.ops s t env target ≠ Val.atom (sem.ops.atomVal atomId) := by
  rw [← instBEq_ext_eq2] at hc
  exact @formContainsNeqAtom_sound d sizes (ExtVar V c) A inferInstance inferInstance
    sem s t env target atomId f hc hf


/-! ### Section 8 proofs: branch-bound value recovery -/

theorem EvalBounds_values {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s : State V sizes A) :
    ∀ (bs : List (StepBound d consts.length V)) (env env' : Env sizes A),
      m.EvalBounds s bs env env' →
      ∃ (ws : List (Val sizes A)) (hlen : ws.length = bs.length),
        env' = pushList env ws ∧
        ∀ (i : Nat) (hi : i < bs.length),
          m.EvalBound s (pushList env (ws.take i)) bs[i] (ws[i]'(by rw [hlen]; exact hi)) := by
  intro bs
  induction bs with
  | nil =>
    intro env env' h
    refine ⟨[], rfl, h, ?_⟩
    intro i hi
    exact absurd hi (Nat.not_lt_zero _)
  | cons b bs ih =>
    intro env env' h
    rcases h with ⟨w, hb, htail⟩
    rcases ih (push env w) env' htail with ⟨ws, hlen, henv, hprop⟩
    refine ⟨w :: ws, by simp [hlen], ?_, ?_⟩
    · simpa [pushList] using henv
    · intro i hi
      cases i with
      | zero =>
        simpa [pushList] using hb
      | succ j =>
        have hj : j < bs.length := Nat.lt_of_succ_lt_succ hi
        have h := hprop j hj
        simpa [pushList, List.take_succ_cons] using h

theorem singleGroupBound_key {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s : State V sizes A) (env : Env sizes A)
    {b : StepBound d consts.length V} {w : Val sizes A} {g : Fin d}
    (hs : isSingleGroupBound g b = true) (hb : m.EvalBound s env b w) :
    ∃ o : Fin (sizes g), w = Val.key ⟨g, o⟩ := by
  cases b with
  | freeDom dom =>
    cases dom with
    | group mask =>
      simp only [isSingleGroupBound] at hs
      have hm : mask = singleMask g := maskEqb_sound hs
      unfold Model.EvalBound at hb
      unfold evalSetPred at hb
      simp only [evalSetPredRec] at hb
      rw [hm] at hb
      have hx := (Val.mem_groupSet_iff (singleMask g) w).mp hb
      rcases hx with ⟨k, hk, hw⟩
      simp only [singleMask] at hk
      have hkg : k.1 = g := beq_iff_eq.mp hk
      cases k with
      | mk g' k' =>
        dsimp only at hkg
        subst hkg
        exact ⟨k', hw⟩
    | expr e =>
      cases e with
      | groupSet mask =>
        simp only [isSingleGroupBound] at hs
        have hm : mask = singleMask g := maskEqb_sound hs
        unfold Model.EvalBound at hb
        unfold evalSetPred at hb
        simp only [evalSetPredRec] at hb
        change Val.mem w (evalExpr m.sem.ops (m.liftS s) (m.liftS s) env (Expr.groupSet mask)) at hb
        rw [evalExpr_groupSet'] at hb
        rw [hm] at hb
        have hx := (Val.mem_groupSet_iff (singleMask g) w).mp hb
        rcases hx with ⟨k, hk, hw⟩
        simp only [singleMask] at hk
        have hkg : k.1 = g := beq_iff_eq.mp hk
        cases k with
        | mk g' k' =>
          dsimp only at hkg
          subst hkg
          exact ⟨k', hw⟩
      | _ => simp [isSingleGroupBound] at hs
    | _ => simp [isSingleGroupBound] at hs
  | _ => simp [isSingleGroupBound] at hs

theorem isBoundOfSort_value {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s : State V sizes A)
    {bs : List (StepBound d consts.length V)} {env env' : Env sizes A}
    (h : m.EvalBounds s bs env env') {g : Fin d} {idx : Nat}
    (hidx : idx < bs.length) (hs : isBoundOfSort bs g idx = true) :
    ∃ o : Fin (sizes g), env' idx = Val.key ⟨g, o⟩ := by
  obtain ⟨ws, hlen, henv, hprop⟩ := EvalBounds_values m s bs env env' h
  unfold isBoundOfSort at hs
  simp only [hidx, ↓reduceDIte] at hs
  let i := bs.length - 1 - idx
  have hi : i < bs.length := by omega
  have hwi : i < ws.length := by rw [hlen]; exact hi
  have hb := hprop i hi
  have hkey := singleGroupBound_key m s (pushList env (ws.take i)) hs hb
  rcases hkey with ⟨o, ho⟩
  refine ⟨o, ?_⟩
  rw [henv]
  have hlook := pushList_lookup_rev env ws i hwi
  have heq : ws.length - 1 - i = idx := by rw [hlen]; omega
  rw [heq] at hlook
  rw [hlook, ho]



/-! ### Section 8 proofs: allocated-bound guard soundness -/

theorem evalExpr_fnApp_var_local {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    {c : Nat} (ops : AtomOps A) (s t : State (ExtVar V c) sizes A) (env : Env sizes A)
    (v : V) (i : Nat) :
    evalExpr ops s t env (.fnApp (.var (Sum.inl v)) (.localVar i)) =
      Val.apply (s (Sum.inl v)) (env i) := rfl

theorem evalExpr_fnApp_nested_var_local {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    {c : Nat} (ops : AtomOps A) (s t : State (ExtVar V c) sizes A) (env : Env sizes A)
    (v : V) (i j : Nat) :
    evalExpr ops s t env (.fnApp (.fnApp (.var (Sum.inl v)) (.localVar i)) (.localVar j)) =
      Val.apply (Val.apply (s (Sum.inl v)) (env i)) (env j) := rfl

theorem guardProvesAllocated_sound {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s : State V sizes A)
    (bounds : List (StepBound d consts.length V))
    (preGuard : Form d (ExtVar V consts.length)) (env : Env sizes A)
    (hEval : m.EvalBounds s bounds emptyEnv env)
    (dbIdx : Nat) (hd : dbIdx < bounds.length)
    (hguard : guardProvesAllocated m.sp.tblVar m.sp.emptyAtom m.sp.mapDefaults
      bounds preGuard dbIdx = true)
    (hform : evalForm m.sem.ops (m.liftS s) (m.liftS s) env preGuard)
    (hmap : m.mapDefaultsHold s)
    {k : Fin (sizes m.sp.gAlloc)} (henv : env dbIdx = m.keyV k) :
    m.tblEntry s k ≠ m.emptyV := by
  unfold guardProvesAllocated at hguard
  simp only [Bool.or_eq_true] at hguard
  have hlift : ∀ v : V, m.liftS s (Sum.inl v) = s v := fun _ => rfl
  rcases hguard with hfirst | hany
  · have hne := formContainsNeqAtom_sound_ext m.sem (m.liftS s) (m.liftS s) env
      (.fnApp (.var (.inl m.sp.tblVar)) (.localVar dbIdx)) m.sp.emptyAtom hfirst hform
    intro hz
    apply hne
    rw [evalExpr_fnApp_var_local]
    rw [henv]
    simpa [Model.tblEntry, Model.emptyV, Model.keyV, hlift] using hz
  · rcases List.any_eq_true.mp hany with ⟨md, hmdmem, hmdcond⟩
    have hmdHold := hmap md hmdmem
    have hmdAtFree := hmdHold.2
    cases hout : md.outerSort with
    | none =>
      simp only [hout] at hmdcond
      have hne := formContainsNeqAtom_sound_ext m.sem (m.liftS s) (m.liftS s) env
        (.fnApp (.var (.inl md.var)) (.localVar dbIdx)) md.defaultAtom hmdcond hform
      intro hz
      have hmdAt := hmdAtFree k hz
      unfold Model.mdAtKey at hmdAt
      rw [hout] at hmdAt
      apply hne
      rw [evalExpr_fnApp_var_local, henv]
      simpa [Model.mapDefaultAtom, Model.keyV, Model.tblEntry,
        Model.emptyV, hlift] using hmdAt
    | some gO =>
      simp only [hout] at hmdcond
      rcases List.any_eq_true.mp hmdcond with ⟨idxDb, hidxmem, hidxcond⟩
      simp only [Bool.and_eq_true] at hidxcond
      rcases hidxcond with ⟨his, hneGuard⟩
      have hidxlt : idxDb < bounds.length := by
        have := List.mem_range.mp hidxmem
        exact this
      obtain ⟨o, ho⟩ := isBoundOfSort_value m s hEval hidxlt his
      have hne := formContainsNeqAtom_sound_ext m.sem (m.liftS s) (m.liftS s) env
        (.fnApp (.fnApp (.var (.inl md.var)) (.localVar idxDb)) (.localVar dbIdx))
        md.defaultAtom hneGuard hform
      intro hz
      have hmdAt := hmdAtFree k hz
      unfold Model.mdAtKey at hmdAt
      rw [hout] at hmdAt
      apply hne
      rw [evalExpr_fnApp_nested_var_local, ho, henv]
      simpa [Model.mapDefaultAtom, Model.keyV, Model.tblEntry, Model.emptyV, hlift] using hmdAt o



/-! ### Section 8 proofs: branch-bound value fixedness under free swaps -/

theorem pushList_take_lookup {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (env : Env sizes A) (ws : List (Val sizes A)) {i j : Nat}
    (hij : j < i) (hi : i ≤ ws.length) :
    pushList env (ws.take i) j = ws[i - 1 - j]'(by omega) := by
  have hlen : (ws.take i).length = i := List.length_take_of_le hi
  have hlt : i - 1 - j < (ws.take i).length := by rw [hlen]; omega
  have h := pushList_lookup_rev env (ws.take i) (i - 1 - j) hlt
  rw [hlen] at h
  rw [show i - 1 - (i - 1 - j) = j by omega] at h
  rw [h]
  simp only [List.getElem_take]

theorem bound_value_fixed_of_check {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s : State V sizes A)
    (a b : Fin (sizes m.sp.gAlloc))
    (hfreeA : m.tblEntry s a = m.emptyV) (hfreeB : m.tblEntry s b = m.emptyV)
    (br : StepBranch d consts.length V)
    (env : Env sizes A) (hEval : m.EvalBounds s br.bounds emptyEnv env)
    (hform : evalForm m.sem.ops (m.liftS s) (m.liftS s) env br.preGuard)
    (hcb : checkStepBounds m.sp.gAlloc m.sp.tblVar m.sp.emptyAtom m.sp.mapDefaults
      m.sp.elemFixedVars br = true)
    (hfree : m.freeSwap s) (htotal : m.tblTotal s) (hinj : m.tblInj s)
    (hmap : m.mapDefaultsHold s) (helem : m.elemFixedHold s) :
    ∀ (ws : List (Val sizes A)) (hlen : ws.length = br.bounds.length),
      env = pushList emptyEnv ws →
      (∀ (i : Nat) (hi : i < br.bounds.length),
        m.EvalBound s (pushList emptyEnv (ws.take i)) br.bounds[i]
          (ws[i]'(by rw [hlen]; exact hi))) →
      ∀ (i : Nat) (hi : i < ws.length),
        renameVal (swapPerm m.sp.gAlloc a b) (ws[i]) = ws[i] := by
  intro ws hlen henv hprop i hi
  have hin : i < br.bounds.length := by omega
  have hcbI := List.all_eq_true.mp hcb i (List.mem_range.mpr hin)
  simp only [hin, ↓reduceDIte] at hcbI
  have hbound := hprop i hin
  have hboundAt : m.EvalBound s (pushList emptyEnv (ws.take i)) br.bounds[i] (ws[i]) := by
    simpa using hbound
  cases hbi : br.bounds[i] with
  | freeDom dom =>
    rw [hbi] at hcbI hboundAt
    simp only [Model.EvalBound] at hboundAt
    exact setPredFreeOfSort_swapPerm m.sem.ops (m.liftS s) (m.liftS s)
      (pushList emptyEnv (ws.take i)) m.sp.gAlloc a b dom hcbI (ws[i]) hboundAt
  | allocSortKey =>
    rw [hbi] at hcbI hboundAt
    simp only [Model.EvalBound] at hboundAt
    rcases hboundAt with ⟨k, hwk⟩
    have hdb : br.bounds.length - 1 - i < br.bounds.length := by omega
    have hlook := pushList_lookup_rev emptyEnv ws i hi
    have heqidx : ws.length - 1 - i = br.bounds.length - 1 - i := by rw [hlen]
    rw [heqidx] at hlook
    have henvdb : env (br.bounds.length - 1 - i) = m.keyV k := by
      rw [henv, hlook]
      simpa [Model.keyV] using hwk
    have hne := guardProvesAllocated_sound m s br.bounds br.preGuard env hEval
      (br.bounds.length - 1 - i) hdb hcbI hform hmap henvdb
    rw [hwk]
    have hkneA : (⟨m.sp.gAlloc, k⟩ : Key sizes) ≠ ⟨m.sp.gAlloc, a⟩ := by
      intro heq
      have hk : k = a := by cases heq; rfl
      subst hk
      exact hne hfreeA
    have hkneB : (⟨m.sp.gAlloc, k⟩ : Key sizes) ≠ ⟨m.sp.gAlloc, b⟩ := by
      intro heq
      have hk : k = b := by cases heq; rfl
      subst hk
      exact hne hfreeB
    rw [Val.rename_key]
    exact congrArg Val.key (swapPerm_toFun_key_ne m.sp.gAlloc a b ⟨m.sp.gAlloc, k⟩ hkneA hkneB)
  | memSetVar v =>
    rw [hbi] at hcbI hboundAt
    simp only [Model.EvalBound] at hboundAt
    obtain ⟨ef, hefmem, hefcond⟩ := List.any_eq_true.mp hcbI
    simp only [Bool.and_eq_true] at hefcond
    obtain ⟨hvarBeq, hisNone⟩ := hefcond
    have hvar : ef.var = v := beq_iff_eq.mp hvarBeq
    have hout : ef.outerSort = none := by
      cases he : ef.outerSort with
      | none => rfl
      | some g => simp [he] at hisNone
    have hfix := (helem ef hefmem).2 a b hfreeA hfreeB
    unfold Model.efFixedAt at hfix
    rw [hout] at hfix
    apply hfix.2 (ws[i])
    have hlift : m.liftS s (Sum.inl v) = s v := rfl
    rw [hlift] at hboundAt
    rwa [← hvar] at hboundAt
  | memMapSetVar v idx =>
    rw [hbi] at hcbI hboundAt
    simp only [Model.EvalBound] at hboundAt
    cases idx with
    | localVar idxDb =>
      obtain ⟨ef, hefmem, hefcond⟩ := List.any_eq_true.mp hcbI
      simp only [Bool.and_eq_true] at hefcond
      obtain ⟨hvarBeq, hefrest⟩ := hefcond
      have hvar : ef.var = v := beq_iff_eq.mp hvarBeq
      cases hout : ef.outerSort with
      | none => simp [hout] at hefrest
      | some gO =>
        simp only [hout] at hefrest
        have hlt : idxDb < i := by
          by_cases h : idxDb < i
          · exact h
          · simp [h] at hefrest
        simp only [hlt, ↓reduceDIte] at hefrest
        have hsbound := hefrest
        let j := i - 1 - idxDb
        have hj : j < br.bounds.length := by omega
        have hbj : br.bounds[j] = br.bounds[i - 1 - idxDb] := rfl
        have hpropj := hprop j hj
        have hboundj : m.EvalBound s (pushList emptyEnv (ws.take j)) br.bounds[j] (ws[j]'(by rw [hlen]; exact hj)) := by
          simpa using hpropj
        have hjval := singleGroupBound_key m s (pushList emptyEnv (ws.take j)) hsbound hboundj
        rcases hjval with ⟨o, ho⟩
        have hidxVal : evalExpr m.sem.ops (m.liftS s) (m.liftS s)
            (pushList emptyEnv (ws.take i)) (.localVar idxDb) = Val.key ⟨gO, o⟩ := by
          change pushList emptyEnv (ws.take i) idxDb = Val.key ⟨gO, o⟩
          have htake := pushList_take_lookup (env := emptyEnv) (ws := ws)
            (i := i) (j := idxDb) hlt (Nat.le_of_lt hi)
          rw [htake]
          simpa [j] using ho
        have hmemInner : Val.mem (ws[i])
            (Val.apply (m.liftS s (.inl v)) (Val.key ⟨gO, o⟩)) := by
          rw [hidxVal] at hboundAt
          simpa using hboundAt
        have hfix := (helem ef hefmem).2 a b hfreeA hfreeB
        unfold Model.efFixedAt at hfix
        rw [hout] at hfix
        have hinner := hfix.2.2 o
        apply hinner.2 (ws[i])
        have hsv : m.liftS s (.inl v) = s ef.var := by rw [← hvar]; rfl
        rw [hsv] at hmemInner
        exact hmemInner
    | _ => simp at hcbI



/-! ### Section 8 proofs: free-swap preservation -/

theorem pushList_rename_fixed {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (env0 : Env sizes A) (ws : List (Val sizes A))
    (henv0 : ∀ i, renameVal p (env0 i) = env0 i)
    (hws : ∀ i (hi : i < ws.length), renameVal p (ws[i]) = ws[i]) :
    ∀ i, renameVal p (pushList env0 ws i) = pushList env0 ws i := by
  have hmap : ws.map (renameVal p) = ws := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      have hw : renameVal p w = w := hws 0 (by simp)
      have htail : ∀ i (hi : i < ws.length), renameVal p (ws[i]) = ws[i] := by
        intro i hi
        have h := hws (i + 1) (by simp [hi])
        simpa using h
      have ih' := ih htail
      simp only [List.map_cons, hw, ih']
  have he : renameEnv p env0 = env0 := funext henv0
  have hpush : renameEnv p (pushList env0 ws) = pushList env0 ws := by
    rw [renameEnv_pushList p env0 ws, hmap, he]
  intro i
  have h := congrFun hpush i
  simpa [renameEnv] using h

theorem branch_env_fixed {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s : State V sizes A)
    (a b : Fin (sizes m.sp.gAlloc))
    (hfreeA : m.tblEntry s a = m.emptyV) (hfreeB : m.tblEntry s b = m.emptyV)
    (br : StepBranch d consts.length V)
    (env : Env sizes A) (hEval : m.EvalBounds s br.bounds emptyEnv env)
    (hform : evalForm m.sem.ops (m.liftS s) (m.liftS s) env br.preGuard)
    (hcb : checkStepBounds m.sp.gAlloc m.sp.tblVar m.sp.emptyAtom m.sp.mapDefaults
      m.sp.elemFixedVars br = true)
    (hfree : m.freeSwap s) (htotal : m.tblTotal s) (hinj : m.tblInj s)
    (hmap : m.mapDefaultsHold s) (helem : m.elemFixedHold s) :
    ∀ i, renameVal (swapPerm m.sp.gAlloc a b) (env i) = env i := by
  obtain ⟨ws, hlen, henv, hprop⟩ := EvalBounds_values m s br.bounds emptyEnv env hEval
  have hws := bound_value_fixed_of_check m s a b hfreeA hfreeB br env hEval hform hcb
    hfree htotal hinj hmap helem ws hlen henv hprop
  rw [henv]
  apply pushList_rename_fixed (swapPerm m.sp.gAlloc a b) emptyEnv ws
  · intro i
    rfl
  · exact hws

theorem table_update_old_entry_empty {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (htotal : m.tblTotal s)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (hvne : vVal ≠ m.emptyV)
    {idx : Fin (sizes m.sp.gAlloc)} (hempty : m.tblEntry t idx = m.emptyV) :
    idx ≠ k ∧ m.tblEntry s idx = m.emptyV := by
  have hmem : ∀ k' : Fin (sizes m.sp.gAlloc),
      Val.mem (m.keyV k') (Val.domain (s m.sp.tblVar)) := by
    intro k'
    rw [htotal.2]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k')).mpr
      ⟨⟨m.sp.gAlloc, k'⟩, by simp [singleMask], rfl⟩
  have happlyK := Val.apply_update_eq htotal.1 (hmem k) vVal
  have htarget : m.tblEntry t idx =
      Val.apply (Val.update (s m.sp.tblVar) (m.keyV k) vVal) (m.keyV idx) := by
    unfold Model.tblEntry
    rw [htbl]
    simp only [Model.keyV]
  have hik_ne : idx ≠ k := by
    intro hik
    subst hik
    rw [htarget, happlyK] at hempty
    exact hvne hempty
  constructor
  · exact hik_ne
  · have hnekey : m.keyV idx ≠ m.keyV k := fun heq => hik_ne (keyV_inj heq)
    have hEq : m.tblEntry t idx = m.tblEntry s idx := by
      calc
        m.tblEntry t idx = Val.apply (Val.update (s m.sp.tblVar) (m.keyV k) vVal) (m.keyV idx) := htarget
        _ = Val.apply (s m.sp.tblVar) (m.keyV idx) := Val.apply_update_ne htotal.1 hnekey vVal
        _ = m.tblEntry s idx := rfl
    rw [hEq] at hempty
    exact hempty

theorem step_freeSwap {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (a b : Fin (sizes m.sp.gAlloc))
    (hrel : m.StepBranchRel s t br)
    (hfreeAt : m.tblEntry t a = m.emptyV) (hfreeBt : m.tblEntry t b = m.emptyV)
    (hfreeS : m.freeSwap s) (htotal : m.tblTotal s) (hinj : m.tblInj s)
    (hmap : m.mapDefaultsHold s) (helem : m.elemFixedHold s)
    (hconsts : constsFreeOfSort m.sp.gAlloc consts = true)
    (hcb : checkStepBounds m.sp.gAlloc m.sp.tblVar m.sp.emptyAtom m.sp.mapDefaults
      m.sp.elemFixedVars br = true)
    (hupdTbl : (match br.allocVal with
      | none => exprEqb (br.updates m.sp.tblVar) (.var (.inl m.sp.tblVar))
      | some vExpr => exprNeqAtom m.sp.emptyAtom br.preGuard vExpr &&
          exprEqb (br.updates m.sp.tblVar)
            (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr))) = true) :
    ∀ v, renameVal (swapPerm m.sp.gAlloc a b) (t v) = t v := by
  let p := swapPerm m.sp.gAlloc a b
  cases halloc : br.allocVal with
  | none =>
    unfold Model.StepBranchRel at hrel
    rcases hrel with ⟨envPre, envUpd, hbounds, hpre, ha, hpost, hupdFn⟩
    rw [halloc] at ha
    simp only at ha
    simp only [halloc] at hupdTbl
    have hupdExpr : br.updates m.sp.tblVar = .var (.inl m.sp.tblVar) :=
      exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hupdTbl
    have htblEq : t m.sp.tblVar = s m.sp.tblVar := by
      rw [hupdFn m.sp.tblVar, hupdExpr]
      rfl
    have ha_s : m.tblEntry s a = m.emptyV := by
      unfold Model.tblEntry at hfreeAt ⊢
      rw [htblEq] at hfreeAt
      exact hfreeAt
    have hb_s : m.tblEntry s b = m.emptyV := by
      unfold Model.tblEntry at hfreeBt ⊢
      rw [htblEq] at hfreeBt
      exact hfreeBt
    have hstate_s : renameState p s = s := funext (hfreeS a b ha_s hb_s)
    have hstate : renameState p (m.liftS s) = m.liftS s := by
      simp only [p, Model.liftS]
      rw [← liftState_rename m.sem.ops (fixesConsts_swapPerm hconsts a b) s, hstate_s]
    have henvFixed := branch_env_fixed m s a b ha_s hb_s br envPre hbounds hpre hcb
      hfreeS htotal hinj hmap helem
    have henvUpdFixed : ∀ i, renameVal p (envUpd i) = envUpd i := by
      rw [ha]
      exact henvFixed
    intro v
    rw [hupdFn v]
    have henvEq : renameEnv p envUpd = envUpd := funext henvUpdFixed
    exact evalExpr_renameEnv_fixed m.sem.ops p (m.liftS s) envUpd hstate henvEq
      (br.updates v)
  | some vExpr =>
    simp only [halloc, Bool.and_eq_true] at hupdTbl
    rcases hupdTbl with ⟨hne, hupdEq⟩
    obtain ⟨envPre, envUpd, k, vVal, hbounds, hpre, hvdef, hvne, hkalloc,
      henvUpd, hpost, hupdFn, htbl⟩ :=
      step_some_tbl_update m s t br vExpr hrel halloc hne hupdEq htotal
    obtain ⟨ha_ne_k, ha_s⟩ := table_update_old_entry_empty m s t k vVal htotal htbl
      hvne hfreeAt
    obtain ⟨hb_ne_k, hb_s⟩ := table_update_old_entry_empty m s t k vVal htotal htbl
      hvne hfreeBt
    have hk_ne_a : k ≠ a := fun h => ha_ne_k h.symm
    have hk_ne_b : k ≠ b := fun h => hb_ne_k h.symm
    have hpreFixed := branch_env_fixed m s a b ha_s hb_s br envPre hbounds hpre hcb
      hfreeS htotal hinj hmap helem
    have hkeyFixed : renameVal p (m.keyV k) = m.keyV k := by
      rw [Model.keyV, Val.rename_key]
      have hka : (⟨m.sp.gAlloc, k⟩ : Key sizes) ≠ ⟨m.sp.gAlloc, a⟩ := by
        intro heq; apply hk_ne_a; cases heq; rfl
      have hkb : (⟨m.sp.gAlloc, k⟩ : Key sizes) ≠ ⟨m.sp.gAlloc, b⟩ := by
        intro heq; apply hk_ne_b; cases heq; rfl
      exact congrArg Val.key (swapPerm_toFun_key_ne m.sp.gAlloc a b
        ⟨m.sp.gAlloc, k⟩ hka hkb)
    have henvUpdFixed : ∀ i, renameVal p (envUpd i) = envUpd i := by
      rw [henvUpd]
      intro i
      cases i with
      | zero => simpa [push] using hkeyFixed
      | succ j => simpa [push] using hpreFixed j
    have hstate_s : renameState p s = s := funext (hfreeS a b ha_s hb_s)
    have hstate : renameState p (m.liftS s) = m.liftS s := by
      simp only [p, Model.liftS]
      rw [← liftState_rename m.sem.ops (fixesConsts_swapPerm hconsts a b) s, hstate_s]
    intro v
    rw [hupdFn v]
    have henvEq : renameEnv p envUpd = envUpd := funext henvUpdFixed
    exact evalExpr_renameEnv_fixed m.sem.ops p (m.liftS s) envUpd hstate henvEq
      (br.updates v)



/-! ### Section 8 proofs: map-update classification shapes -/

theorem classifyMapUpd_unchanged {d cLen : Nat} {V : Type} [DecidableEq V]
    {mv : V} {outerSort : Option (Fin d)} {hasAlloc : Bool}
    {bounds : List (StepBound d cLen V)} {upd : Expr d (ExtVar V cLen)}
    (h : classifyMapUpd mv outerSort hasAlloc bounds upd = some .unchanged) :
    exprEqb upd (.var (.inl mv)) = true := by
  unfold classifyMapUpd at h
  by_cases hfirst : exprEqb upd (.var (.inl mv)) = true
  · exact hfirst
  · have hfalse : exprEqb upd (.var (.inl mv)) = false := by
      cases hb : exprEqb upd (.var (.inl mv)) <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · simp at h
    · cases houter : outerSort <;> simp only [houter] at h
      all_goals split at h <;> simp_all

theorem classifyMapUpd_single0 {d cLen : Nat} {V : Type} [DecidableEq V]
    {mv : V} {outerSort : Option (Fin d)} {hasAlloc : Bool}
    {bounds : List (StepBound d cLen V)} {upd : Expr d (ExtVar V cLen)}
    {valExpr : Expr d (ExtVar V cLen)}
    (h : classifyMapUpd mv outerSort hasAlloc bounds upd = some (.single0 valExpr)) :
    outerSort = none ∧ hasAlloc = true ∧
    ∃ v : V, upd = .except (.var (.inl v)) (.localVar 0) valExpr ∧ v = mv := by
  unfold classifyMapUpd at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · cases houter : outerSort with
      | none =>
        simp only [houter] at h
        cases upd with
        | except base key rhs =>
          cases base with
          | var bv =>
            cases bv with
            | inl v =>
              cases key with
              | localVar i =>
                cases i with
                | zero =>
                  simp only at h
                  split at h
                  · rename_i hbeq
                    injection h with hval
                    cases hval
                    exact ⟨rfl, by cases hasAlloc <;> simp_all, v, rfl, beq_iff_eq.mp hbeq⟩
                  · simp at h
                | succ _ => simp at h
              | _ => simp at h
            | inr _ => simp at h
          | _ => simp at h
        | _ => simp at h
      | some g =>
        simp only [houter] at h
        split at h <;> simp_all



theorem classifyMapUpd_broadcast1 {d cLen : Nat} {V : Type} [DecidableEq V]
    {mv : V} {outerSort : Option (Fin d)} {hasAlloc : Bool}
    {bounds : List (StepBound d cLen V)} {upd : Expr d (ExtVar V cLen)}
    {gOuter : Fin d} {valExpr : Expr d (ExtVar V cLen)}
    (h : classifyMapUpd mv outerSort hasAlloc bounds upd = some (.broadcast1 gOuter valExpr)) :
    outerSort = some gOuter ∧ hasAlloc = true ∧
    ∃ (m : GroupMask d) (v : V),
      upd = .fnConstruct (.groupSet m)
          (.except (.fnApp (.var (.inl v)) (.localVar 0)) (.localVar 1) valExpr) ∧
      maskEqb m (singleMask gOuter) = true ∧ v = mv := by
  unfold classifyMapUpd at h
  by_cases hfirst : exprEqb upd (.var (.inl mv)) = true
  · simp only [hfirst, ↓reduceIte] at h
    simp at h
  · have hfalse : exprEqb upd (.var (.inl mv)) = false := by
      cases hb : exprEqb upd (.var (.inl mv)) <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h
    cases hasAlloc with
    | false => simp at h
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases houter : outerSort with
      | none =>
        simp only [houter] at h
        split at h <;> simp_all
      | some g =>
        simp only [houter] at h
        split at h
        · split at h
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            injection h with hk
            cases hk
            refine ⟨rfl, rfl, _, _, rfl, hcond.1, ?_⟩
            exact beq_iff_eq.mp hcond.2
          · simp at h
        · split at h <;> simp_all
        · simp at h

theorem classifyMapUpd_single1 {d cLen : Nat} {V : Type} [DecidableEq V]
    {mv : V} {outerSort : Option (Fin d)} {hasAlloc : Bool}
    {bounds : List (StepBound d cLen V)} {upd : Expr d (ExtVar V cLen)}
    {idx : Nat} {valExpr : Expr d (ExtVar V cLen)}
    (h : classifyMapUpd mv outerSort hasAlloc bounds upd = some (.single1 idx valExpr)) :
    hasAlloc = true ∧
    ∃ (gOuter : Fin d) (v1 : V) (idxDb : Nat),
      outerSort = some gOuter ∧
      upd = .except (.var (.inl v1)) (.localVar idxDb)
          (.except (.localVar 0) (.localVar 1) valExpr) ∧
      v1 = mv ∧ idxDb > 0 ∧ isBoundOfSort bounds gOuter (idxDb - 1) = true ∧
      idx = idxDb - 1 := by
  unfold classifyMapUpd at h
  by_cases hfirst : exprEqb upd (.var (.inl mv)) = true
  · simp only [hfirst, ↓reduceIte] at h
    simp at h
  · have hfalse : exprEqb upd (.var (.inl mv)) = false := by
      cases hb : exprEqb upd (.var (.inl mv)) <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h
    cases hasAlloc with
    | false => simp at h
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases houter : outerSort with
      | none =>
        simp only [houter] at h
        split at h <;> simp_all
      | some g =>
        simp only [houter] at h
        split at h
        · split at h <;> simp_all
        · split at h
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            injection h with hk
            cases hk
            rcases hcond with ⟨⟨hvbeq, hidxpos⟩, hsort⟩
            refine ⟨rfl, g, _, _, rfl, rfl, beq_iff_eq.mp hvbeq, ?_, hsort, rfl⟩
            simpa using hidxpos
          · simp at h
        · simp at h


/-! ### Section 8 proofs: map-default preservation (unchanged / single0) -/

theorem md_unchanged_preserved {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envUpd : Env sizes A)
    (md : MapDefaultSpec d V)
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (hupd : exprEqb (br.updates md.var) (.var (.inl md.var)) = true)
    (hfreeOld : ∀ l : Fin (sizes m.sp.gAlloc),
      m.tblEntry t l = m.emptyV → m.tblEntry s l = m.emptyV)
    (hmdTotal : m.mdTotal s md)
    (hmdAt : ∀ l : Fin (sizes m.sp.gAlloc),
      m.tblEntry s l = m.emptyV → m.mdAtKey s md l) :
    m.mdTotal t md ∧
    ∀ l : Fin (sizes m.sp.gAlloc), m.tblEntry t l = m.emptyV → m.mdAtKey t md l := by
  have hupdExpr : br.updates md.var = .var (.inl md.var) :=
    exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hupd
  have htval : t md.var = s md.var := by
    rw [hupdFn md.var, hupdExpr]
    rfl
  constructor
  · unfold Model.mdTotal at hmdTotal ⊢
    rw [htval]
    exact hmdTotal
  · intro l hl
    unfold Model.mdAtKey at hmdAt ⊢
    rw [htval]
    exact hmdAt l (hfreeOld l hl)

theorem md_single0_preserved {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (md : MapDefaultSpec d V) (valExpr : Expr d (ExtVar V consts.length))
    (hne : br.allocVal = some (br.allocVal.getD .err))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hupd : br.updates md.var =
      .except (.var (.inl md.var)) (.localVar 0) valExpr)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (hvne : vVal ≠ m.emptyV)
    (htotal : m.tblTotal s)
    (houter : md.outerSort = none)
    (hmdTotal : m.mdTotal s md)
    (hmdAt : ∀ l : Fin (sizes m.sp.gAlloc),
      m.tblEntry s l = m.emptyV → m.mdAtKey s md l) :
    m.mdTotal t md ∧
    ∀ l : Fin (sizes m.sp.gAlloc), m.tblEntry t l = m.emptyV → m.mdAtKey t md l := by
  have htot := hmdTotal
  unfold Model.mdTotal at htot
  rw [houter] at htot
  have hsvOld : Val.isSingleValuedFn (s md.var) := htot.1
  have hdomOld : Val.domain (s md.var) = Val.groupSet (singleMask m.sp.gAlloc) := htot.2
  have hmemKey : ∀ k' : Fin (sizes m.sp.gAlloc),
      Val.mem (m.keyV k') (Val.domain (s md.var)) := by
    intro k'
    rw [hdomOld]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k')).mpr
      ⟨⟨m.sp.gAlloc, k'⟩, by simp [singleMask], rfl⟩
  have hmapsK : Val.mapsTo (s md.var) (m.keyV k) (Val.apply (s md.var) (m.keyV k)) :=
    Val.mapsTo_of_mem_domain hsvOld (hmemKey k)
  have hlk : Val.fnLookup (s md.var) (m.keyV k) =
      some (Val.apply (s md.var) (m.keyV k)) :=
    Val.fnLookup_unique hmapsK (fun w hw => hsvOld.2 _ _ _ hw hmapsK)
  have heval := eval_except_val m.sem.ops (m.liftS s) (m.liftS s) envUpd
    (.var (.inl md.var)) (.localVar 0) valExpr
    (bv := s md.var) (kv := m.keyV k)
    (old := Val.apply (s md.var) (m.keyV k))
    (val := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      (push envUpd (Val.apply (s md.var) (m.keyV k))) valExpr)
    (by rfl) (by rw [henvUpd]; rfl) hsvOld.1 hlk rfl
  have htval : t md.var = Val.update (s md.var) (m.keyV k)
      (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s md.var) (m.keyV k))) valExpr) := by
    rw [hupdFn md.var, hupd, heval]
    simp only [hsvOld.1, hlk, ↓reduceIte]
  constructor
  · unfold Model.mdTotal
    rw [houter]
    rw [htval]
    exact ⟨Val.isSingleValuedFn_update hsvOld (m.keyV k) _,
      (Val.domain_update hsvOld.1 (m.keyV k) _).trans hdomOld⟩
  · intro l hl
    obtain ⟨hlk, hlOld⟩ := table_update_old_entry_empty m s t k vVal htotal htbl hvne hl
    have hneKey : m.keyV l ≠ m.keyV k := by
      intro heq
      exact hlk (keyV_inj heq)
    unfold Model.mdAtKey at hmdAt ⊢
    rw [houter] at hmdAt ⊢
    dsimp only at hmdAt ⊢
    rw [htval]
    simp only [Model.keyV] at hneKey ⊢
    rw [Val.apply_update_ne hsvOld hneKey]
    exact hmdAt l hlOld



/-! ### Section 8 proofs: map-default preservation (broadcast1) -/

theorem evalExpr_fnConstruct_step {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A)
    (dom body : Expr d V) :
    evalExpr ops s t env (.fnConstruct dom body) =
      Val.fnConstruct (evalExpr ops s t env dom)
        (fun v => evalExprRec ops s t (fun _ => Val.err) (push env v) body) := rfl

theorem md_broadcast1_preserved {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (md : MapDefaultSpec d V) (gOuter : Fin d) (msk : GroupMask d)
    (valExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hupd : br.updates md.var =
      .fnConstruct (.groupSet msk)
        (.except (.fnApp (.var (.inl md.var)) (.localVar 0)) (.localVar 1) valExpr))
    (hmask : maskEqb msk (singleMask gOuter) = true)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (hvne : vVal ≠ m.emptyV)
    (htotal : m.tblTotal s)
    (houter : md.outerSort = some gOuter)
    (hmdTotal : m.mdTotal s md)
    (hmdAt : ∀ l : Fin (sizes m.sp.gAlloc),
      m.tblEntry s l = m.emptyV → m.mdAtKey s md l) :
    m.mdTotal t md ∧
    ∀ l : Fin (sizes m.sp.gAlloc), m.tblEntry t l = m.emptyV → m.mdAtKey t md l := by
  have hmaskEq : msk = singleMask gOuter := maskEqb_sound hmask
  have htot := hmdTotal
  unfold Model.mdTotal at htot
  rw [houter] at htot
  have hsvOuter : Val.isSingleValuedFn (s md.var) := htot.1
  have hdomOuter : Val.domain (s md.var) = Val.groupSet (singleMask gOuter) := htot.2.1
  have hinner : ∀ o : Fin (sizes gOuter),
      Val.isSingleValuedFn (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) ∧
      Val.domain (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) =
        Val.groupSet (singleMask m.sp.gAlloc) := htot.2.2
  have hmemOuter : ∀ o : Fin (sizes gOuter),
      Val.mem (Val.key ⟨gOuter, o⟩) (Val.domain (s md.var)) := by
    intro o
    rw [hdomOuter]
    exact (Val.mem_groupSet_iff (singleMask gOuter) (Val.key ⟨gOuter, o⟩)).mpr
      ⟨⟨gOuter, o⟩, by simp [singleMask], rfl⟩
  -- body evaluation at each outer key
  have hbodyO : ∀ o : Fin (sizes gOuter),
      evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.key ⟨gOuter, o⟩))
        (.except (.fnApp (.var (.inl md.var)) (.localVar 0)) (.localVar 1) valExpr) =
        Val.update (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) (m.keyV k)
          (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push (push envUpd (Val.key ⟨gOuter, o⟩))
              (Val.apply (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) (m.keyV k))) valExpr) := by
    intro o
    have hbase : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.key ⟨gOuter, o⟩))
        (.fnApp (.var (.inl md.var)) (.localVar 0)) =
        Val.apply (s md.var) (Val.key ⟨gOuter, o⟩) := by
      rfl
    have hkey : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.key ⟨gOuter, o⟩)) (.localVar 1) = m.keyV k := by
      simp only [evalExprRec, push]
      rw [henvUpd]
      rfl
    have hfn := (hinner o).1
    have hdomInner := (hinner o).2
    have hmemKey : Val.mem (m.keyV k)
        (Val.domain (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩))) := by
      rw [hdomInner]
      exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
        ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩
    have hmaps := Val.mapsTo_of_mem_domain hfn hmemKey
    have hlk := Val.fnLookup_unique hmaps (fun w hw => hfn.2 _ _ _ hw hmaps)
    have hex := eval_except_val m.sem.ops (m.liftS s) (m.liftS s)
      (push envUpd (Val.key ⟨gOuter, o⟩))
      (.fnApp (.var (.inl md.var)) (.localVar 0)) (.localVar 1) valExpr
      hbase hkey hfn.1 hlk rfl
    simp only [hfn.1, hlk, ↓reduceIte] at hex
    simpa [evalExpr] using hex
  have happlyO : ∀ o : Fin (sizes gOuter),
      Val.apply (t md.var) (Val.key ⟨gOuter, o⟩) =
        Val.update (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) (m.keyV k)
          (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push (push envUpd (Val.key ⟨gOuter, o⟩))
              (Val.apply (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) (m.keyV k))) valExpr) := by
    intro o
    rw [hupdFn md.var, hupd, hmaskEq, evalExpr_fnConstruct_step, evalExpr_groupSet']
    rw [val_fnConstruct_groupSet_apply_gen gOuter _ o]
    exact hbodyO o
  have htval : t md.var = Val.fnConstruct (Val.groupSet (singleMask gOuter))
      (fun w => evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd w)
        (.except (.fnApp (.var (.inl md.var)) (.localVar 0)) (.localVar 1) valExpr)) := by
    rw [hupdFn md.var, hupd, hmaskEq]
    rfl
  constructor
  · unfold Model.mdTotal
    rw [houter, htval]
    refine ⟨val_fnConstruct_groupSet_singleValued_gen gOuter _, ?_, ?_⟩
    · exact val_domain_fnConstruct_groupSet_gen gOuter _
    · intro o
      rw [val_fnConstruct_groupSet_apply_gen gOuter _ o, hbodyO o]
      have hfn := (hinner o).1
      have hdomInner := (hinner o).2
      exact ⟨Val.isSingleValuedFn_update hfn (m.keyV k) _,
        (Val.domain_update hfn.1 (m.keyV k) _).trans hdomInner⟩
  · intro l hl
    obtain ⟨hlk, hlOld⟩ := table_update_old_entry_empty m s t k vVal htotal htbl hvne hl
    have hneKey : m.keyV l ≠ m.keyV k := fun heq => hlk (keyV_inj heq)
    unfold Model.mdAtKey at hmdAt ⊢
    rw [houter] at hmdAt ⊢
    dsimp only at hmdAt ⊢
    intro o
    rw [happlyO o]
    have hfn := (hinner o).1
    have hdomInner := (hinner o).2
    have hneKey' : Val.key ⟨m.sp.gAlloc, l⟩ ≠ m.keyV k := by
      simpa [Model.keyV] using hneKey
    rw [Val.apply_update_ne hfn hneKey']
    exact hmdAt l hlOld o



/-! ### Section 8 proofs: map-default preservation (single1) -/

theorem md_single1_preserved {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (md : MapDefaultSpec d V) (gOuter : Fin d) (idxDb : Nat)
    (valExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hupd : br.updates md.var =
      .except (.var (.inl md.var)) (.localVar idxDb)
        (.except (.localVar 0) (.localVar 1) valExpr))
    (hidxpos : idxDb > 0)
    (hEval : m.EvalBounds s br.bounds emptyEnv envPre)
    (hbound : isBoundOfSort br.bounds gOuter (idxDb - 1) = true)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (hvne : vVal ≠ m.emptyV)
    (htotal : m.tblTotal s)
    (houter : md.outerSort = some gOuter)
    (hmdTotal : m.mdTotal s md)
    (hmdAt : ∀ l : Fin (sizes m.sp.gAlloc),
      m.tblEntry s l = m.emptyV → m.mdAtKey s md l) :
    m.mdTotal t md ∧
    ∀ l : Fin (sizes m.sp.gAlloc), m.tblEntry t l = m.emptyV → m.mdAtKey t md l := by
  have hidxlt : idxDb - 1 < br.bounds.length := by
    by_cases hlt : idxDb - 1 < br.bounds.length
    · exact hlt
    · exfalso
      have hfalse : isBoundOfSort br.bounds gOuter (idxDb - 1) = false := by
        unfold isBoundOfSort
        simp [hlt]
      rw [hfalse] at hbound
      exact Bool.noConfusion hbound
  obtain ⟨o, ho⟩ := isBoundOfSort_value m s hEval hidxlt hbound
  obtain ⟨j, hj⟩ : ∃ j, idxDb = j + 1 := ⟨idxDb - 1, by omega⟩
  have hjidx : j = idxDb - 1 := by omega
  have hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err) envUpd
      (.localVar idxDb) = Val.key ⟨gOuter, o⟩ := by
    simp only [evalExprRec]
    rw [henvUpd]
    have hpush : push envPre (m.keyV k) (j + 1) = envPre j := rfl
    rw [hj, hpush, hjidx]
    exact ho
  have htot := hmdTotal
  unfold Model.mdTotal at htot ⊢
  rw [houter] at htot
  rw [houter]
  have hsvOuter : Val.isSingleValuedFn (s md.var) := htot.1
  have hdomOuter : Val.domain (s md.var) = Val.groupSet (singleMask gOuter) := htot.2.1
  have hinner : ∀ o : Fin (sizes gOuter),
      Val.isSingleValuedFn (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) ∧
      Val.domain (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) =
        Val.groupSet (singleMask m.sp.gAlloc) := htot.2.2
  have hmemOuter : ∀ o : Fin (sizes gOuter),
      Val.mem (Val.key ⟨gOuter, o⟩) (Val.domain (s md.var)) := by
    intro o'
    rw [hdomOuter]
    exact (Val.mem_groupSet_iff (singleMask gOuter) (Val.key ⟨gOuter, o'⟩)).mpr
      ⟨⟨gOuter, o'⟩, by simp [singleMask], rfl⟩
  have hmapsO : Val.mapsTo (s md.var) (Val.key ⟨gOuter, o⟩)
      (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) :=
    Val.mapsTo_of_mem_domain hsvOuter (hmemOuter o)
  have hlkO := Val.fnLookup_unique hmapsO (fun w hw => hsvOuter.2 _ _ _ hw hmapsO)
  -- evaluate inner `.except`
  have hinnerEval : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      (push envUpd (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)))
      (.except (.localVar 0) (.localVar 1) valExpr) =
      Val.update (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) (m.keyV k)
        (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          (push (push envUpd (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)))
            (Val.apply (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) (m.keyV k))) valExpr) := by
    have hbase : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩))) (.localVar 0) =
        Val.apply (s md.var) (Val.key ⟨gOuter, o⟩) := by rfl
    have hkey : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩))) (.localVar 1) = m.keyV k := by
      simp only [evalExprRec, push]
      rw [henvUpd]
      rfl
    have hfn := (hinner o).1
    have hdomInner := (hinner o).2
    have hmemKey : Val.mem (m.keyV k)
        (Val.domain (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩))) := by
      rw [hdomInner]
      exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
        ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩
    have hmaps := Val.mapsTo_of_mem_domain hfn hmemKey
    have hlk := Val.fnLookup_unique hmaps (fun w hw => hfn.2 _ _ _ hw hmaps)
    have hex := eval_except_val m.sem.ops (m.liftS s) (m.liftS s)
      (push envUpd (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)))
      (.localVar 0) (.localVar 1) valExpr hbase hkey hfn.1 hlk rfl
    simp only [hfn.1, hlk, ↓reduceIte] at hex
    simpa [evalExpr] using hex
  -- evaluate outer `.except`
  have houterEval := eval_except_val m.sem.ops (m.liftS s) (m.liftS s) envUpd
    (.var (.inl md.var)) (.localVar idxDb)
    (.except (.localVar 0) (.localVar 1) valExpr)
    (bv := s md.var) (kv := Val.key ⟨gOuter, o⟩)
    (old := Val.apply (s md.var) (Val.key ⟨gOuter, o⟩))
    (val := Val.update (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) (m.keyV k)
      (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push (push envUpd (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)))
          (Val.apply (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) (m.keyV k))) valExpr))
    (by rfl) hkeyO hsvOuter.1 hlkO (by
      change evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)))
        (.except (.localVar 0) (.localVar 1) valExpr) = _
      exact hinnerEval)
  have htval : t md.var = Val.update (s md.var) (Val.key ⟨gOuter, o⟩)
      (Val.update (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) (m.keyV k)
        (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          (push (push envUpd (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)))
            (Val.apply (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) (m.keyV k))) valExpr)) := by
    rw [hupdFn md.var, hupd, houterEval]
    simp only [hsvOuter.1, hlkO, ↓reduceIte]
  have happlyO : ∀ o' : Fin (sizes gOuter),
      Val.apply (t md.var) (Val.key ⟨gOuter, o'⟩) =
        if o' = o then
          Val.update (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) (m.keyV k)
            (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
              (push (push envUpd (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)))
                (Val.apply (Val.apply (s md.var) (Val.key ⟨gOuter, o⟩)) (m.keyV k))) valExpr)
        else Val.apply (s md.var) (Val.key ⟨gOuter, o'⟩) := by
    intro o'
    rw [htval]
    by_cases hoo : o' = o
    · subst o'
      rw [Val.apply_update_eq hsvOuter (hmemOuter o)]
      simp
    · have hkeyne : (Val.key (A := A) ⟨gOuter, o'⟩ : Val sizes A) ≠ Val.key ⟨gOuter, o⟩ := by
        intro heq
        have hk := Val.key_inj heq
        cases hk
        exact hoo rfl
      rw [Val.apply_update_ne hsvOuter hkeyne]
      simp [hoo]
  constructor
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [htval]
      exact Val.isSingleValuedFn_update hsvOuter _ _
    · rw [htval]
      exact (Val.domain_update hsvOuter.1 _ _).trans hdomOuter
    · intro o'
      rw [happlyO o']
      by_cases hoo : o' = o
      · subst o'
        simp only [↓reduceIte]
        exact ⟨Val.isSingleValuedFn_update (hinner o).1 _ _,
          (Val.domain_update (hinner o).1.1 _ _).trans (hinner o).2⟩
      · simp only [hoo, ↓reduceIte]
        exact hinner o'
  · intro l hl
    obtain ⟨hlk, hlOld⟩ := table_update_old_entry_empty m s t k vVal htotal htbl hvne hl
    have hneKey : m.keyV l ≠ m.keyV k := fun heq => hlk (keyV_inj heq)
    unfold Model.mdAtKey at hmdAt ⊢
    rw [houter] at hmdAt ⊢
    dsimp only at hmdAt ⊢
    intro o'
    rw [happlyO o']
    by_cases hoo : o' = o
    · subst o'
      simp only [↓reduceIte]
      have hfn := (hinner o).1
      have hneKey' : Val.key ⟨m.sp.gAlloc, l⟩ ≠ m.keyV k := by
        simpa [Model.keyV] using hneKey
      rw [Val.apply_update_ne hfn hneKey']
      exact hmdAt l hlOld o
    · simp only [hoo, ↓reduceIte]
      exact hmdAt l hlOld o'



/-! ### Section 8 proofs: mapDefaultsHold preservation -/

theorem step_mapDefaultsHold {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (hrel : m.StepBranchRel s t br)
    (hupdTbl : (match br.allocVal with
      | none => exprEqb (br.updates m.sp.tblVar) (.var (.inl m.sp.tblVar))
      | some vExpr => exprNeqAtom m.sp.emptyAtom br.preGuard vExpr &&
          exprEqb (br.updates m.sp.tblVar)
            (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr))) = true)
    (htotal : m.tblTotal s) (hmap : m.mapDefaultsHold s)
    (hclass : ∀ md ∈ m.sp.mapDefaults, (classifyMapUpd md.var md.outerSort
      br.allocVal.isSome br.bounds (br.updates md.var)).isSome = true) :
    m.mapDefaultsHold t := by
  intro md hmdmem
  have hmdc := hclass md hmdmem
  have hmdTotal := (hmap md hmdmem).1
  have hmdAt := (hmap md hmdmem).2
  obtain ⟨kind, hkind⟩ : ∃ kind, classifyMapUpd md.var md.outerSort
      br.allocVal.isSome br.bounds (br.updates md.var) = some kind := by
    cases h : classifyMapUpd md.var md.outerSort br.allocVal.isSome br.bounds (br.updates md.var) with
    | none => simp [h] at hmdc
    | some k => exact ⟨k, rfl⟩
  cases halloc : br.allocVal with
  | none =>
    simp only [halloc] at hupdTbl
    have hupdExpr : br.updates m.sp.tblVar = .var (.inl m.sp.tblVar) :=
      exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hupdTbl
    unfold Model.StepBranchRel at hrel
    rcases hrel with ⟨envPre, envUpd, hbounds, hpre, ha, hpost, hupdFn⟩
    rw [halloc] at ha
    simp only at ha
    have hrel' := hupdExpr
    have htblEq : t m.sp.tblVar = s m.sp.tblVar := by
      rw [hupdFn m.sp.tblVar, hupdExpr]
      rfl
    have hfreeOld : ∀ l : Fin (sizes m.sp.gAlloc),
        m.tblEntry t l = m.emptyV → m.tblEntry s l = m.emptyV := by
      intro l hl
      unfold Model.tblEntry at hl ⊢
      rw [htblEq] at hl
      exact hl
    simp only [halloc, Option.isSome_none] at hkind
    -- only unchanged can classify with hasAlloc=false
    cases kind with
    | unchanged =>
      have hchg := classifyMapUpd_unchanged hkind
      have hpres := md_unchanged_preserved m s t br envUpd md hupdFn hchg hfreeOld hmdTotal hmdAt
      exact ⟨hpres.1, hpres.2⟩
    | single0 valExpr =>
      obtain ⟨_, hhas, _⟩ := classifyMapUpd_single0 hkind
      simp at hhas
    | broadcast1 gOuter valExpr =>
      obtain ⟨_, hhas, _⟩ := classifyMapUpd_broadcast1 hkind
      simp at hhas
    | single1 idx valExpr =>
      obtain ⟨hhas, _⟩ := classifyMapUpd_single1 hkind
      simp at hhas
  | some vExpr =>
    simp only [halloc, Bool.and_eq_true] at hupdTbl
    rcases hupdTbl with ⟨hne, hupdEq⟩
    obtain ⟨envPre, envUpd, k, vVal, hbounds, hpre, hvdef, hvne, hkalloc,
      henvUpd, hpost, hupdFn, htbl⟩ :=
      step_some_tbl_update m s t br vExpr hrel halloc hne hupdEq htotal
    simp only [halloc, Option.isSome_some] at hkind
    cases kind with
    | unchanged =>
      have hchg := classifyMapUpd_unchanged hkind
      have hfreeOld : ∀ l : Fin (sizes m.sp.gAlloc),
          m.tblEntry t l = m.emptyV → m.tblEntry s l = m.emptyV := by
        intro l hl
        exact (table_update_old_entry_empty m s t k vVal htotal htbl hvne hl).2
      have hpres := md_unchanged_preserved m s t br envUpd md hupdFn hchg hfreeOld hmdTotal hmdAt
      exact ⟨hpres.1, hpres.2⟩
    | single0 valExpr =>
      obtain ⟨houter, _, v, hupdShape, hv⟩ := classifyMapUpd_single0 hkind
      subst v
      have hpres := md_single0_preserved m s t br envPre envUpd k vVal md valExpr
        (by simp [halloc]) hupdFn henvUpd hupdShape htbl hvne htotal houter hmdTotal hmdAt
      exact ⟨hpres.1, hpres.2⟩
    | broadcast1 gOuter valExpr =>
      obtain ⟨houter, _, msk, v, hupdShape, hmask, hv⟩ :=
        classifyMapUpd_broadcast1 hkind
      subst v
      have hpres := md_broadcast1_preserved m s t br envPre envUpd k vVal md gOuter msk
        valExpr hupdFn henvUpd hupdShape hmask htbl hvne htotal houter hmdTotal hmdAt
      exact ⟨hpres.1, hpres.2⟩
    | single1 idx valExpr =>
      obtain ⟨_, gOuter, v1, idxDb, houter, hupdShape, hv1, hidxpos, hbound, hidx⟩ :=
        classifyMapUpd_single1 hkind
      subst v1
      have hpres := md_single1_preserved m s t br envPre envUpd k vVal md gOuter idxDb
        valExpr hupdFn henvUpd hupdShape hidxpos hbounds hbound htbl hvne htotal
        houter hmdTotal hmdAt
      exact ⟨hpres.1, hpres.2⟩


/-! ### Section 8 proofs: set-update classification shapes -/

theorem classifySetUpd_unchanged {d cLen : Nat} {V : Type} [DecidableEq V]
    {ev : V} {outerSort : Option (Fin d)} {hasAlloc : Bool}
    {bounds : List (StepBound d cLen V)} {upd : Expr d (ExtVar V cLen)}
    (h : classifySetUpd ev outerSort hasAlloc bounds upd = some .unchanged) :
    exprEqb upd (.var (.inl ev)) = true := by
  unfold classifySetUpd at h
  by_cases hfirst : exprEqb upd (.var (.inl ev)) = true
  · exact hfirst
  · have hfalse : exprEqb upd (.var (.inl ev)) = false := by
      cases hb : exprEqb upd (.var (.inl ev)) <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h
    cases houter : outerSort <;> simp only [houter] at h
    all_goals (repeat (first | split at h | simp_all))

theorem classifySetUpd_add0 {d cLen : Nat} {V : Type} [DecidableEq V]
    {ev : V} {outerSort : Option (Fin d)} {hasAlloc : Bool}
    {bounds : List (StepBound d cLen V)} {upd : Expr d (ExtVar V cLen)}
    {elem : Expr d (ExtVar V cLen)}
    (h : classifySetUpd ev outerSort hasAlloc bounds upd = some (.add0 elem)) :
    outerSort = none ∧
    ∃ v : V, upd = .cup (.var (.inl v)) (.setEnum [elem]) ∧ v = ev := by
  unfold classifySetUpd at h
  by_cases hfirst : exprEqb upd (.var (.inl ev)) = true
  · simp only [hfirst, ↓reduceIte] at h
    simp at h
  · have hfalse : exprEqb upd (.var (.inl ev)) = false := by
      cases hb : exprEqb upd (.var (.inl ev)) <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h
    cases outerSort with
    | none =>
      simp only at h
      cases upd with
      | cup a b =>
        cases a with
        | var av =>
          cases av with
          | inl v =>
            cases b with
            | setEnum xs =>
              cases xs with
              | nil => simp at h
              | cons e rest =>
                cases rest with
                | nil =>
                  simp only at h
                  split at h
                  · rename_i hbeq
                    injection h with hkind
                    cases hkind
                    exact ⟨rfl, v, rfl, beq_iff_eq.mp hbeq⟩
                  · simp at h
                | cons _ _ => simp at h
            | _ => repeat (first | split at h | simp_all)
          | inr _ => simp at h
        | _ => repeat (first | split at h | simp_all)
      | _ => repeat (first | split at h | simp_all)
    | some g => repeat (first | split at h | simp_all)

theorem classifySetUpd_rem0 {d cLen : Nat} {V : Type} [DecidableEq V]
    {ev : V} {outerSort : Option (Fin d)} {hasAlloc : Bool}
    {bounds : List (StepBound d cLen V)} {upd : Expr d (ExtVar V cLen)}
    {elem : Expr d (ExtVar V cLen)}
    (h : classifySetUpd ev outerSort hasAlloc bounds upd = some (.rem0 elem)) :
    outerSort = none ∧
    ∃ v : V, upd = .setMinus (.var (.inl v)) (.setEnum [elem]) ∧ v = ev := by
  unfold classifySetUpd at h
  by_cases hfirst : exprEqb upd (.var (.inl ev)) = true
  · simp only [hfirst, ↓reduceIte] at h
    simp at h
  · have hfalse : exprEqb upd (.var (.inl ev)) = false := by
      cases hb : exprEqb upd (.var (.inl ev)) <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h
    cases outerSort with
    | none =>
      simp only at h
      cases upd with
      | setMinus a b =>
        cases a with
        | var av =>
          cases av with
          | inl v =>
            cases b with
            | setEnum xs =>
              cases xs with
              | nil => simp at h
              | cons e rest =>
                cases rest with
                | nil =>
                  simp only at h
                  split at h
                  · rename_i hbeq
                    injection h with hkind
                    cases hkind
                    exact ⟨rfl, v, rfl, beq_iff_eq.mp hbeq⟩
                  · simp at h
                | cons _ _ => simp at h
            | _ => repeat (first | split at h | simp_all)
          | inr _ => simp at h
        | _ => repeat (first | split at h | simp_all)
      | _ => repeat (first | split at h | simp_all)
    | some g => repeat (first | split at h | simp_all)



theorem classifySetUpd_broadcastAdd1 {d cLen : Nat} {V : Type} [DecidableEq V]
    {ev : V} {outerSort : Option (Fin d)} {hasAlloc : Bool}
    {bounds : List (StepBound d cLen V)} {upd : Expr d (ExtVar V cLen)}
    {gOuter : Fin d} {elem : Expr d (ExtVar V cLen)}
    (h : classifySetUpd ev outerSort hasAlloc bounds upd = some (.broadcastAdd1 gOuter elem)) :
    outerSort = some gOuter ∧
    ∃ (m : GroupMask d) (v : V),
      upd = .fnConstruct (.groupSet m)
          (.cup (.fnApp (.var (.inl v)) (.localVar 0)) (.setEnum [elem])) ∧
      maskEqb m (singleMask gOuter) = true ∧ v = ev := by
  unfold classifySetUpd at h
  by_cases hfirst : exprEqb upd (.var (.inl ev)) = true
  · simp only [hfirst, ↓reduceIte] at h
    simp at h
  · have hfalse : exprEqb upd (.var (.inl ev)) = false := by
      cases hb : exprEqb upd (.var (.inl ev)) <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h
    cases outerSort with
    | none => simp only at h; repeat (first | split at h | simp_all)
    | some g =>
      simp only at h
      split at h
      · split at h
        · simp_all
        · cases h
      · split at h <;> simp_all
      · split at h <;> simp_all
      · simp at h



/-! ### Section 8 proofs: combined core step invariant -/

theorem step_core_valid {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (hrel : m.StepBranchRel s t br)
    (hupdTbl : (match br.allocVal with
      | none => exprEqb (br.updates m.sp.tblVar) (.var (.inl m.sp.tblVar))
      | some vExpr => exprNeqAtom m.sp.emptyAtom br.preGuard vExpr &&
          exprEqb (br.updates m.sp.tblVar)
            (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr))) = true)
    (hlast : (match m.sp.lastVar with
      | none => true
      | some (lv, _) => match br.allocVal with
        | none => exprEqb (br.updates lv) (.var (.inl lv))
        | some _ => exprEqb (br.updates lv) (.localVar 0)) = true)
    (hmapClass : ∀ md ∈ m.sp.mapDefaults, (classifyMapUpd md.var md.outerSort
      br.allocVal.isSome br.bounds (br.updates md.var)).isSome = true)
    (hconsts : constsFreeOfSort m.sp.gAlloc consts = true)
    (hcb : checkStepBounds m.sp.gAlloc m.sp.tblVar m.sp.emptyAtom m.sp.mapDefaults
      m.sp.elemFixedVars br = true)
    (htotal : m.tblTotal s) (hinj : m.tblInj s) (hfree : m.freeSwap s)
    (hmap : m.mapDefaultsHold s) (helem : m.elemFixedHold s)
    (hlastV : m.lastValid s) :
    m.tblTotal t ∧ m.tblInj t ∧ m.freeSwap t ∧
    m.mapDefaultsHold t ∧ m.lastValid t := by
  have htblInv : m.tblTotal t ∧ m.tblInj t := by
    cases halloc : br.allocVal with
    | none =>
      simp only [halloc] at hupdTbl
      obtain ⟨envPre, envUpd, hbounds, hpre, henv, hpost, hupdFn, htblEq⟩ :=
        step_none_tbl_update m s t br hrel halloc hupdTbl
      constructor
      · unfold Model.tblTotal
        rw [htblEq]
        exact htotal
      · intro k1 k2 hne heq
        apply hinj k1 k2
        · unfold Model.tblEntry at hne ⊢
          rw [htblEq] at hne
          exact hne
        · unfold Model.tblEntry at heq ⊢
          rw [htblEq] at heq
          exact heq
    | some vExpr =>
      simp only [halloc, Bool.and_eq_true] at hupdTbl
      rcases hupdTbl with ⟨hne, hupdEq⟩
      exact step_some_tbl_inv m s t br vExpr hrel halloc hne hupdEq htotal hinj
  have hfreeT : m.freeSwap t := by
    intro a b ha hb
    exact step_freeSwap m s t br a b hrel ha hb hfree htotal hinj hmap helem
      hconsts hcb hupdTbl
  have hmapT : m.mapDefaultsHold t :=
    step_mapDefaultsHold m s t br hrel hupdTbl htotal hmap hmapClass
  have hlastT : m.lastValid t :=
    step_lastValid m s t br hrel hlast hlastV
  exact ⟨htblInv.1, htblInv.2, hfreeT, hmapT, hlastT⟩


theorem classifySetUpd_singleAdd1 {d cLen : Nat} {V : Type} [DecidableEq V]
    {ev : V} {outerSort : Option (Fin d)} {hasAlloc : Bool}
    {bounds : List (StepBound d cLen V)} {upd : Expr d (ExtVar V cLen)}
    {idx : Nat} {elem : Expr d (ExtVar V cLen)}
    (h : classifySetUpd ev outerSort hasAlloc bounds upd = some (.singleAdd1 idx elem)) :
    ∃ (gOuter : Fin d) (v1 : V) (idxDb : Nat),
      outerSort = some gOuter ∧
      upd = .except (.var (.inl v1)) (.localVar idxDb)
          (.cup (.localVar 0) (.setEnum [elem])) ∧
      v1 = ev ∧
      (if hasAlloc = true then 1 else 0) ≤ idxDb ∧
      isBoundOfSort bounds gOuter (idxDb - (if hasAlloc = true then 1 else 0)) = true ∧
      idx = idxDb - (if hasAlloc = true then 1 else 0) := by
  unfold classifySetUpd at h
  by_cases hfirst : exprEqb upd (.var (.inl ev)) = true
  · simp only [hfirst, ↓reduceIte] at h
    simp at h
  · have hfalse : exprEqb upd (.var (.inl ev)) = false := by
      cases hb : exprEqb upd (.var (.inl ev)) <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h
    cases outerSort with
    | none => simp only at h; split at h <;> simp_all
    | some g =>
      simp only at h
      split at h
      · simp_all
      · rename_i _ a2 v1 idxDb elemH
        by_cases hb : ((v1 == ev) && decide ((if hasAlloc = true then 1 else 0) ≤ idxDb) &&
            isBoundOfSort bounds g (idxDb - (if hasAlloc = true then 1 else 0))) = true
        · simp only [hb, ↓reduceIte] at h
          injection h with hk
          cases hk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          rcases hb with ⟨⟨hvbeq, hidx⟩, hsort⟩
          exact ⟨g, v1, idxDb, rfl, rfl, beq_iff_eq.mp hvbeq, hidx, hsort, rfl⟩
        · have hbf : ((v1 == ev) && decide ((if hasAlloc = true then 1 else 0) ≤ idxDb) &&
            isBoundOfSort bounds g (idxDb - (if hasAlloc = true then 1 else 0))) = false := by
            cases hx : ((v1 == ev) && decide ((if hasAlloc = true then 1 else 0) ≤ idxDb) &&
              isBoundOfSort bounds g (idxDb - (if hasAlloc = true then 1 else 0))) <;> simp_all
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
          cases h
      · simp_all
      · simp_all

theorem classifySetUpd_singleRem1 {d cLen : Nat} {V : Type} [DecidableEq V]
    {ev : V} {outerSort : Option (Fin d)} {hasAlloc : Bool}
    {bounds : List (StepBound d cLen V)} {upd : Expr d (ExtVar V cLen)}
    {idx : Nat} {elem : Expr d (ExtVar V cLen)}
    (h : classifySetUpd ev outerSort hasAlloc bounds upd = some (.singleRem1 idx elem)) :
    ∃ (gOuter : Fin d) (v1 : V) (idxDb : Nat),
      outerSort = some gOuter ∧
      upd = .except (.var (.inl v1)) (.localVar idxDb)
          (.setMinus (.localVar 0) (.setEnum [elem])) ∧
      v1 = ev ∧
      (if hasAlloc = true then 1 else 0) ≤ idxDb ∧
      isBoundOfSort bounds gOuter (idxDb - (if hasAlloc = true then 1 else 0)) = true ∧
      idx = idxDb - (if hasAlloc = true then 1 else 0) := by
  unfold classifySetUpd at h
  by_cases hfirst : exprEqb upd (.var (.inl ev)) = true
  · simp only [hfirst, ↓reduceIte] at h
    simp at h
  · have hfalse : exprEqb upd (.var (.inl ev)) = false := by
      cases hb : exprEqb upd (.var (.inl ev)) <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h
    cases outerSort with
    | none => simp only at h; split at h <;> simp_all
    | some g =>
      simp only at h
      split at h
      · simp_all
      · simp_all
      · rename_i _ a2 v1 idxDb elemH
        by_cases hb : ((v1 == ev) && decide ((if hasAlloc = true then 1 else 0) ≤ idxDb) &&
            isBoundOfSort bounds g (idxDb - (if hasAlloc = true then 1 else 0))) = true
        · simp only [hb, ↓reduceIte] at h
          injection h with hk
          cases hk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          rcases hb with ⟨⟨hvbeq, hidx⟩, hsort⟩
          exact ⟨g, v1, idxDb, rfl, rfl, beq_iff_eq.mp hvbeq, hidx, hsort, rfl⟩
        · have hbf : ((v1 == ev) && decide ((if hasAlloc = true then 1 else 0) ≤ idxDb) &&
            isBoundOfSort bounds g (idxDb - (if hasAlloc = true then 1 else 0))) = false := by
            cases hx : ((v1 == ev) && decide ((if hasAlloc = true then 1 else 0) ≤ idxDb) &&
              isBoundOfSort bounds g (idxDb - (if hasAlloc = true then 1 else 0))) <;> simp_all
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
          cases h
      · simp_all


/-! ### Section 8 proofs: elemFixedHold preservation (unchanged) -/

theorem ef_unchanged_preserved {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envUpd : Env sizes A)
    (ef : ElemFixedSpec d V)
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (hupd : exprEqb (br.updates ef.var) (.var (.inl ef.var)) = true)
    (hfreeOld : ∀ l : Fin (sizes m.sp.gAlloc),
      m.tblEntry t l = m.emptyV → m.tblEntry s l = m.emptyV)
    (htot : m.efTotal s ef)
    (hfix : ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry s a = m.emptyV) (hb : m.tblEntry s b = m.emptyV),
      m.efFixedAt s ef a b ha hb) :
    m.efTotal t ef ∧
    ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry t a = m.emptyV) (hb : m.tblEntry t b = m.emptyV),
      m.efFixedAt t ef a b ha hb := by
  have hupdExpr : br.updates ef.var = .var (.inl ef.var) :=
    exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hupd
  have htval : t ef.var = s ef.var := by
    rw [hupdFn ef.var, hupdExpr]
    rfl
  constructor
  · unfold Model.efTotal at htot ⊢
    rw [htval]
    exact htot
  · intro a b ha hb
    unfold Model.efFixedAt at hfix ⊢
    rw [htval]
    exact hfix a b (hfreeOld a ha) (hfreeOld b hb)


/-! ### Section 8 proofs: elemFixedHold preservation (add0) -/

theorem evalExpr_cup' {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A)
    (a b : Expr d V) :
    evalExpr ops s t env (.cup a b) = Val.cup (evalExpr ops s t env a) (evalExpr ops s t env b) := rfl

theorem evalExpr_setEnum_single' {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A)
    (e : Expr d V) :
    evalExpr ops s t env (.setEnum [e]) = Val.set [evalExpr ops s t env e] := rfl

theorem ef_add0_preserved {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envUpd : Env sizes A)
    (ef : ElemFixedSpec d V) (elemExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (hupd : br.updates ef.var =
      .cup (.var (.inl ef.var)) (.setEnum [elemExpr]))
    (houter : ef.outerSort = none)
    (hfreeOld : ∀ l : Fin (sizes m.sp.gAlloc),
      m.tblEntry t l = m.emptyV → m.tblEntry s l = m.emptyV)
    (helemFix : ∀ (a b : Fin (sizes m.sp.gAlloc))
      (_ha : m.tblEntry t a = m.emptyV) (_hb : m.tblEntry t b = m.emptyV),
      renameVal (swapPerm m.sp.gAlloc a b)
        (evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd elemExpr) =
      evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd elemExpr)
    (htot : m.efTotal s ef)
    (hfix : ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry s a = m.emptyV) (hb : m.tblEntry s b = m.emptyV),
      m.efFixedAt s ef a b ha hb) :
    m.efTotal t ef ∧
    ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry t a = m.emptyV) (hb : m.tblEntry t b = m.emptyV),
      m.efFixedAt t ef a b ha hb := by
  have htval : t ef.var = Val.cup (s ef.var)
      (Val.set [evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd elemExpr]) := by
    rw [hupdFn ef.var, hupd, evalExpr_cup', evalExpr_setEnum_single']
    simp only [evalExpr]
    rfl
  have holdSet : Val.isSet (s ef.var) := by
    unfold Model.efTotal at htot
    rw [houter] at htot
    exact htot
  constructor
  · unfold Model.efTotal
    rw [houter, htval]
    exact Val.isSet_cup holdSet (Val.isSet_set _)
  · intro a b ha hb
    unfold Model.efFixedAt
    rw [houter, htval]
    refine ⟨Val.isSet_cup holdSet (Val.isSet_set _), ?_⟩
    intro w hw
    have hw' := (Val.mem_cup_iff holdSet (Val.isSet_set _) w).mp hw
    rcases hw' with hwOld | hwNew
    · have holdFix := hfix a b (hfreeOld a ha) (hfreeOld b hb)
      unfold Model.efFixedAt at holdFix
      rw [houter] at holdFix
      exact holdFix.2 w hwOld
    · have hwEq : w = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd elemExpr := by
        rw [Val.mem_set_iff] at hwNew
        simpa using hwNew
      rw [hwEq]
      exact helemFix a b ha hb


/-! ### Section 8 proofs: step environment fixedness and set-add step -/

theorem step_env_fixed {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (a b : Fin (sizes m.sp.gAlloc))
    (hrel : m.StepBranchRel s t br)
    (hfreeAt : m.tblEntry t a = m.emptyV) (hfreeBt : m.tblEntry t b = m.emptyV)
    (hupdTbl : (match br.allocVal with
      | none => exprEqb (br.updates m.sp.tblVar) (.var (.inl m.sp.tblVar))
      | some vExpr => exprNeqAtom m.sp.emptyAtom br.preGuard vExpr &&
          exprEqb (br.updates m.sp.tblVar)
            (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr))) = true)
    (hfreeS : m.freeSwap s) (htotal : m.tblTotal s) (hinj : m.tblInj s)
    (hmap : m.mapDefaultsHold s) (helem : m.elemFixedHold s)
    (hcb : checkStepBounds m.sp.gAlloc m.sp.tblVar m.sp.emptyAtom m.sp.mapDefaults
      m.sp.elemFixedVars br = true) :
    ∃ (envPre envUpd : Env sizes A),
      m.EvalBounds s br.bounds emptyEnv envPre ∧
      evalForm m.sem.ops (m.liftS s) (m.liftS s) envPre br.preGuard ∧
      (∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v)) ∧
      renameState (swapPerm m.sp.gAlloc a b) s = s ∧
      (∀ i, renameVal (swapPerm m.sp.gAlloc a b) (envUpd i) = envUpd i) ∧
      (match br.allocVal with
       | none => envUpd = envPre
       | some _ => ∃ k : Fin (sizes m.sp.gAlloc), envUpd = push envPre (m.keyV k)) := by
  let p := swapPerm m.sp.gAlloc a b
  cases halloc : br.allocVal with
  | none =>
    unfold Model.StepBranchRel at hrel
    rcases hrel with ⟨envPre, envUpd, hbounds, hpre, ha, hpost, hupdFn⟩
    rw [halloc] at ha
    simp only at ha
    simp only [halloc] at hupdTbl
    have hupdExpr : br.updates m.sp.tblVar = .var (.inl m.sp.tblVar) :=
      exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hupdTbl
    have htblEq : t m.sp.tblVar = s m.sp.tblVar := by
      rw [hupdFn m.sp.tblVar, hupdExpr]
      rfl
    have ha_s : m.tblEntry s a = m.emptyV := by
      unfold Model.tblEntry at hfreeAt ⊢
      rw [htblEq] at hfreeAt
      exact hfreeAt
    have hb_s : m.tblEntry s b = m.emptyV := by
      unfold Model.tblEntry at hfreeBt ⊢
      rw [htblEq] at hfreeBt
      exact hfreeBt
    have hstate_s : renameState p s = s := funext (hfreeS a b ha_s hb_s)
    have henvFixed := branch_env_fixed m s a b ha_s hb_s br envPre hbounds hpre hcb
      hfreeS htotal hinj hmap helem
    exact ⟨envPre, envUpd, hbounds, hpre, hupdFn, hstate_s,
      by rw [ha]; exact henvFixed, by simp only [halloc]; exact ha⟩
  | some vExpr =>
    simp only [halloc, Bool.and_eq_true] at hupdTbl
    rcases hupdTbl with ⟨hne, hupdEq⟩
    obtain ⟨envPre, envUpd, k, vVal, hbounds, hpre, hvdef, hvne, hkalloc,
      henvUpd, hpost, hupdFn, htbl⟩ :=
      step_some_tbl_update m s t br vExpr hrel halloc hne hupdEq htotal
    obtain ⟨ha_ne_k, ha_s⟩ := table_update_old_entry_empty m s t k vVal htotal htbl
      hvne hfreeAt
    obtain ⟨hb_ne_k, hb_s⟩ := table_update_old_entry_empty m s t k vVal htotal htbl
      hvne hfreeBt
    have hk_ne_a : k ≠ a := fun h => ha_ne_k h.symm
    have hk_ne_b : k ≠ b := fun h => hb_ne_k h.symm
    have hpreFixed := branch_env_fixed m s a b ha_s hb_s br envPre hbounds hpre hcb
      hfreeS htotal hinj hmap helem
    have hkeyFixed : renameVal p (m.keyV k) = m.keyV k := by
      rw [Model.keyV, Val.rename_key]
      have hka : (⟨m.sp.gAlloc, k⟩ : Key sizes) ≠ ⟨m.sp.gAlloc, a⟩ := by
        intro heq; apply hk_ne_a; cases heq; rfl
      have hkb : (⟨m.sp.gAlloc, k⟩ : Key sizes) ≠ ⟨m.sp.gAlloc, b⟩ := by
        intro heq; apply hk_ne_b; cases heq; rfl
      exact congrArg Val.key (swapPerm_toFun_key_ne m.sp.gAlloc a b
        ⟨m.sp.gAlloc, k⟩ hka hkb)
    have henvUpdFixed : ∀ i, renameVal p (envUpd i) = envUpd i := by
      rw [henvUpd]
      intro i
      cases i with
      | zero => simpa [push] using hkeyFixed
      | succ j => simpa [push] using hpreFixed j
    have hstate_s : renameState p s = s := funext (hfreeS a b ha_s hb_s)
    exact ⟨envPre, envUpd, hbounds, hpre, hupdFn, hstate_s, henvUpdFixed,
      by simp only [halloc]; exact ⟨k, henvUpd⟩⟩

theorem step_freeOld {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (hrel : m.StepBranchRel s t br)
    (hupdTbl : (match br.allocVal with
      | none => exprEqb (br.updates m.sp.tblVar) (.var (.inl m.sp.tblVar))
      | some vExpr => exprNeqAtom m.sp.emptyAtom br.preGuard vExpr &&
          exprEqb (br.updates m.sp.tblVar)
            (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr))) = true)
    (htotal : m.tblTotal s) :
    ∀ l : Fin (sizes m.sp.gAlloc),
      m.tblEntry t l = m.emptyV → m.tblEntry s l = m.emptyV := by
  cases halloc : br.allocVal with
  | none =>
    simp only [halloc] at hupdTbl
    obtain ⟨envPre, envUpd, hbounds, hpre, henv, hpost, hupdFn, htblEq⟩ :=
      step_none_tbl_update m s t br hrel halloc hupdTbl
    intro l hl
    unfold Model.tblEntry at hl ⊢
    rw [htblEq] at hl
    exact hl
  | some vExpr =>
    simp only [halloc, Bool.and_eq_true] at hupdTbl
    rcases hupdTbl with ⟨hne, hupdEq⟩
    obtain ⟨envPre, envUpd, k, vVal, hbounds, hpre, hvdef, hvne, hkalloc,
      henvUpd, hpost, hupdFn, htbl⟩ :=
      step_some_tbl_update m s t br vExpr hrel halloc hne hupdEq htotal
    intro l hl
    exact (table_update_old_entry_empty m s t k vVal htotal htbl hvne hl).2

theorem ef_add0_fixedAt_exp {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envUpd : Env sizes A)
    (ef : ElemFixedSpec d V) (elemExpr : Expr d (ExtVar V consts.length))
    (a b : Fin (sizes m.sp.gAlloc))
    (ha : m.tblEntry t a = m.emptyV) (hb : m.tblEntry t b = m.emptyV)
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (hupd : br.updates ef.var =
      .cup (.var (.inl ef.var)) (.setEnum [elemExpr]))
    (houter : ef.outerSort = none)
    (hfreeOld : ∀ l : Fin (sizes m.sp.gAlloc),
      m.tblEntry t l = m.emptyV → m.tblEntry s l = m.emptyV)
    (helemFix : renameVal (swapPerm m.sp.gAlloc a b)
      (evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd elemExpr) =
      evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd elemExpr)
    (htot : m.efTotal s ef)
    (hfix : ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry s a = m.emptyV) (hb : m.tblEntry s b = m.emptyV),
      m.efFixedAt s ef a b ha hb) :
    m.efFixedAt t ef a b ha hb := by
  have htval : t ef.var = Val.cup (s ef.var)
      (Val.set [evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd elemExpr]) := by
    rw [hupdFn ef.var, hupd, evalExpr_cup', evalExpr_setEnum_single']
    simp only [evalExpr]
    rfl
  have holdSet : Val.isSet (s ef.var) := by
    unfold Model.efTotal at htot
    rw [houter] at htot
    exact htot
  unfold Model.efFixedAt
  rw [houter, htval]
  refine ⟨Val.isSet_cup holdSet (Val.isSet_set _), ?_⟩
  intro w hw
  have hw' := (Val.mem_cup_iff holdSet (Val.isSet_set _) w).mp hw
  rcases hw' with hwOld | hwNew
  · have holdFix := hfix a b (hfreeOld a ha) (hfreeOld b hb)
    unfold Model.efFixedAt at holdFix
    rw [houter] at holdFix
    exact holdFix.2 w hwOld
  · have hwEq : w = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd elemExpr := by
      rw [Val.mem_set_iff] at hwNew
      simpa using hwNew
    rw [hwEq]
    exact helemFix

theorem ef_add0_step {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (hrel : m.StepBranchRel s t br)
    (hupdTbl : (match br.allocVal with
      | none => exprEqb (br.updates m.sp.tblVar) (.var (.inl m.sp.tblVar))
      | some vExpr => exprNeqAtom m.sp.emptyAtom br.preGuard vExpr &&
          exprEqb (br.updates m.sp.tblVar)
            (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr))) = true)
    (hfreeS : m.freeSwap s) (htotal : m.tblTotal s) (hinj : m.tblInj s)
    (hmap : m.mapDefaultsHold s) (helem : m.elemFixedHold s)
    (hconsts : constsFreeOfSort m.sp.gAlloc consts = true)
    (hcb : checkStepBounds m.sp.gAlloc m.sp.tblVar m.sp.emptyAtom m.sp.mapDefaults
      m.sp.elemFixedVars br = true)
    (ef : ElemFixedSpec d V) (hefmem : ef ∈ m.sp.elemFixedVars)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdShape : br.updates ef.var =
      .cup (.var (.inl ef.var)) (.setEnum [elemExpr]))
    (houter : ef.outerSort = none) :
    m.efTotal t ef ∧
    ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry t a = m.emptyV) (hb : m.tblEntry t b = m.emptyV),
      m.efFixedAt t ef a b ha hb := by
  have htot : m.efTotal s ef := (helem ef hefmem).1
  have hfix : ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry s a = m.emptyV) (hb : m.tblEntry s b = m.emptyV),
      m.efFixedAt s ef a b ha hb := (helem ef hefmem).2
  have hfreeOld := step_freeOld m s t br hrel hupdTbl htotal
  have hsetOld : Val.isSet (s ef.var) := by
    unfold Model.efTotal at htot
    rw [houter] at htot
    exact htot
  constructor
  · have hrel0 := hrel
    unfold Model.StepBranchRel at hrel0
    rcases hrel0 with ⟨envPre, envUpd, hbounds, hpre, ha0, hpost, hupdFn⟩
    have htval : t ef.var = Val.cup (s ef.var)
        (Val.set [evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd elemExpr]) := by
      rw [hupdFn ef.var, hupdShape, evalExpr_cup', evalExpr_setEnum_single']
      simp only [evalExpr]
      rfl
    unfold Model.efTotal
    rw [houter, htval]
    exact Val.isSet_cup hsetOld (Val.isSet_set _)
  · intro a b ha hb
    obtain ⟨ePr, eUp, hEval, hPre, hUpdFn, hstate_s, henvFixed, _hshape⟩ :=
      step_env_fixed m s t br a b hrel ha hb hupdTbl hfreeS htotal hinj hmap helem hcb
    have hstate : renameState (swapPerm m.sp.gAlloc a b) (m.liftS s) = m.liftS s := by
      simp only [Model.liftS]
      rw [← liftState_rename m.sem.ops (fixesConsts_swapPerm hconsts a b) s, hstate_s]
    have helemFix : renameVal (swapPerm m.sp.gAlloc a b)
        (evalExpr m.sem.ops (m.liftS s) (m.liftS s) eUp elemExpr) =
        evalExpr m.sem.ops (m.liftS s) (m.liftS s) eUp elemExpr :=
      evalExpr_renameEnv_fixed m.sem.ops (swapPerm m.sp.gAlloc a b) (m.liftS s) eUp
        hstate (funext henvFixed) elemExpr
    exact ef_add0_fixedAt_exp m s t br eUp ef elemExpr a b ha hb hUpdFn hupdShape
      houter hfreeOld helemFix htot hfix


/-! ### Section 8 proofs: elemFixedHold preservation (rem0 core) -/

theorem evalExpr_setMinus' {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A)
    (a b : Expr d V) :
    evalExpr ops s t env (.setMinus a b) =
      Val.setMinus (evalExpr ops s t env a) (evalExpr ops s t env b) := rfl

theorem ef_rem0_step {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envUpd : Env sizes A)
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (helem : m.elemFixedHold s)
    (ef : ElemFixedSpec d V) (hefmem : ef ∈ m.sp.elemFixedVars)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdShape : br.updates ef.var =
      .setMinus (.var (.inl ef.var)) (.setEnum [elemExpr]))
    (houter : ef.outerSort = none)
    (hfreeOld : ∀ l : Fin (sizes m.sp.gAlloc),
      m.tblEntry t l = m.emptyV → m.tblEntry s l = m.emptyV)
    (hsetNew : Val.isSet (Val.setMinus (s ef.var)
      (Val.set [evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd elemExpr])))
    (hsubset : ∀ w : Val sizes A,
      Val.mem w (Val.setMinus (s ef.var)
        (Val.set [evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd elemExpr])) →
      Val.mem w (s ef.var)) :
    m.efTotal t ef ∧
    ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry t a = m.emptyV) (hb : m.tblEntry t b = m.emptyV),
      m.efFixedAt t ef a b ha hb := by
  have htot : m.efTotal s ef := (helem ef hefmem).1
  have hfix : ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry s a = m.emptyV) (hb : m.tblEntry s b = m.emptyV),
      m.efFixedAt s ef a b ha hb := (helem ef hefmem).2
  have htval : t ef.var = Val.setMinus (s ef.var)
      (Val.set [evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd elemExpr]) := by
    rw [hupdFn ef.var, hupdShape, evalExpr_setMinus', evalExpr_setEnum_single']
    simp only [evalExpr]
    rfl
  constructor
  · unfold Model.efTotal
    rw [houter, htval]
    exact hsetNew
  · intro a b ha hb
    have holdFix := hfix a b (hfreeOld a ha) (hfreeOld b hb)
    unfold Model.efFixedAt at holdFix ⊢
    rw [houter] at holdFix
    dsimp only at holdFix
    rw [houter, htval]
    refine ⟨hsetNew, fun w hw => ?_⟩
    exact holdFix.2 w (hsubset w hw)


/-! ### Section 8 proofs: setMinus membership and full rem0 preservation -/

theorem mem_setMinus_single {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (a : Val sizes A) (e v : Val sizes A) :
    Val.mem v (Val.setMinus a (Val.set [e])) ↔ Val.mem v a ∧ v ≠ e := by
  classical
  induction a using Quotient.ind with
  | _ sr =>
    unfold Val.setMinus
    have hb : Val.isSet (Val.set [e]) := trivial
    simp only [hb, ↓reduceIte]
    cases sr with
    | set xs =>
      rw [show Val.setFilter (Quotient.mk (valSetoid (Key sizes) A) (RawVal.set xs))
          (fun x => ¬ Val.mem x (Val.set [e])) =
        Val.set ((xs.map mkVal).filter (fun x => @decide (¬ Val.mem x (Val.set [e]))
          (Classical.propDecidable _))) from rfl]
      change Val.mem v (Val.set ((xs.map mkVal).filter (fun x => @decide (¬ Val.mem x (Val.set [e]))
          (Classical.propDecidable _)))) ↔
        (∃ y ∈ xs, mkVal y = v) ∧ v ≠ e
      simp only [Val.mem_set_iff, List.mem_filter, List.mem_map, decide_eq_true_eq,
        Val.mem_set_iff]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hne⟩
        refine ⟨⟨y, hy, rfl⟩, ?_⟩
        intro hve
        apply hne
        rw [hve]
        simp
      · rintro ⟨⟨y, hy, rfl⟩, hne⟩
        refine ⟨⟨y, hy, rfl⟩, ?_⟩
        intro hm
        apply hne
        simpa using hm
    | _ =>
      change (False ↔ False ∧ v ≠ e)
      simp
theorem isSet_setFilter' {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (a : Val sizes A) (pred : Val sizes A → Prop) (ha : Val.isSet a) :
    Val.isSet (Val.setFilter a pred) := by
  classical
  induction a using Quotient.ind with
  | _ sr =>
    cases sr with
    | set xs => exact trivial
    | _ => exact False.elim ha

theorem isSet_setMinus_single {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (a : Val sizes A) (e : Val sizes A) (ha : Val.isSet a) :
    Val.isSet (Val.setMinus a (Val.set [e])) := by
  unfold Val.setMinus
  have hb : Val.isSet (Val.set [e]) := trivial
  simp only [hb, ↓reduceIte]
  exact isSet_setFilter' a _ ha

theorem ef_rem0_step_full {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envUpd : Env sizes A)
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (helem : m.elemFixedHold s)
    (ef : ElemFixedSpec d V) (hefmem : ef ∈ m.sp.elemFixedVars)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdShape : br.updates ef.var =
      .setMinus (.var (.inl ef.var)) (.setEnum [elemExpr]))
    (houter : ef.outerSort = none)
    (hfreeOld : ∀ l : Fin (sizes m.sp.gAlloc),
      m.tblEntry t l = m.emptyV → m.tblEntry s l = m.emptyV) :
    m.efTotal t ef ∧
    ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry t a = m.emptyV) (hb : m.tblEntry t b = m.emptyV),
      m.efFixedAt t ef a b ha hb := by
  have htot : m.efTotal s ef := (helem ef hefmem).1
  have hsetOld : Val.isSet (s ef.var) := by
    unfold Model.efTotal at htot
    rw [houter] at htot
    exact htot
  have hsetNew : Val.isSet (Val.setMinus (s ef.var)
      (Val.set [evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd elemExpr])) :=
    isSet_setMinus_single (s ef.var) _ hsetOld
  exact ef_rem0_step m s t br envUpd hupdFn helem ef hefmem elemExpr hupdShape
    houter hfreeOld hsetNew (fun w hw => ((mem_setMinus_single (s ef.var) _ w).mp hw).1)


/-! ### Section 8 proofs: elemFixedHold preservation (broadcastAdd1) -/

theorem ef_broadcastAdd1_step {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (hrel : m.StepBranchRel s t br)
    (hupdTbl : (match br.allocVal with
      | none => exprEqb (br.updates m.sp.tblVar) (.var (.inl m.sp.tblVar))
      | some vExpr => exprNeqAtom m.sp.emptyAtom br.preGuard vExpr &&
          exprEqb (br.updates m.sp.tblVar)
            (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr))) = true)
    (hfreeS : m.freeSwap s) (htotal : m.tblTotal s) (hinj : m.tblInj s)
    (hmap : m.mapDefaultsHold s) (helem : m.elemFixedHold s)
    (hconsts : constsFreeOfSort m.sp.gAlloc consts = true)
    (hcb : checkStepBounds m.sp.gAlloc m.sp.tblVar m.sp.emptyAtom m.sp.mapDefaults
      m.sp.elemFixedVars br = true)
    (ef : ElemFixedSpec d V) (hefmem : ef ∈ m.sp.elemFixedVars)
    (gOuter : Fin d) (msk : GroupMask d) (hgOuter : gOuter ≠ m.sp.gAlloc)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdShape : br.updates ef.var =
      .fnConstruct (.groupSet msk)
        (.cup (.fnApp (.var (.inl ef.var)) (.localVar 0)) (.setEnum [elemExpr])))
    (hmask : maskEqb msk (singleMask gOuter) = true)
    (houter : ef.outerSort = some gOuter) :
    m.efTotal t ef ∧
    ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry t a = m.emptyV) (hb : m.tblEntry t b = m.emptyV),
      m.efFixedAt t ef a b ha hb := by
  have hrel0 := hrel
  unfold Model.StepBranchRel at hrel
  rcases hrel with ⟨envPre, envUpd, hbounds, hpre, ha0, hpost, hupdFn⟩
  have hmaskEq : msk = singleMask gOuter := maskEqb_sound hmask
  have hfreeOld := step_freeOld m s t br hrel0 hupdTbl htotal
  have htot : m.efTotal s ef := (helem ef hefmem).1
  have hfixAll : ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry s a = m.emptyV) (hb : m.tblEntry s b = m.emptyV),
      m.efFixedAt s ef a b ha hb := (helem ef hefmem).2
  have htotOuter := htot
  unfold Model.efTotal at htotOuter
  rw [houter] at htotOuter
  have hsvOuter : Val.isSingleValuedFn (s ef.var) := htotOuter.1
  have hdomOuter : Val.domain (s ef.var) = Val.groupSet (singleMask gOuter) := htotOuter.2.1
  have hinnerSetOld : ∀ o : Fin (sizes gOuter),
      Val.isSet (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩)) := htotOuter.2.2
  have hbodyExact : ∀ o : Fin (sizes gOuter),
      evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.key ⟨gOuter, o⟩))
        (.cup (.fnApp (.var (.inl ef.var)) (.localVar 0)) (.setEnum [elemExpr])) =
        Val.cup (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩))
          (Val.set [evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push envUpd (Val.key ⟨gOuter, o⟩)) elemExpr]) := by
    intro o
    rfl
  have htval : t ef.var = Val.fnConstruct (Val.groupSet (singleMask gOuter))
      (fun v => evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd v)
        (.cup (.fnApp (.var (.inl ef.var)) (.localVar 0)) (.setEnum [elemExpr]))) := by
    rw [hupdFn ef.var, hupdShape, hmaskEq, evalExpr_fnConstruct_step, evalExpr_groupSet']
  have happlyO : ∀ o : Fin (sizes gOuter),
      Val.apply (t ef.var) (Val.key ⟨gOuter, o⟩) =
        Val.cup (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩))
          (Val.set [evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push envUpd (Val.key ⟨gOuter, o⟩)) elemExpr]) := by
    intro o
    rw [htval, val_fnConstruct_groupSet_apply_gen gOuter _ o]
    exact hbodyExact o
  have hmonoRange : 0 < sizes gOuter → True := fun _ => trivial
  constructor
  · unfold Model.efTotal
    rw [houter, htval]
    refine ⟨val_fnConstruct_groupSet_singleValued_gen gOuter _, ?_, ?_⟩
    · exact val_domain_fnConstruct_groupSet_gen gOuter _
    · intro o
      rw [val_fnConstruct_groupSet_apply_gen gOuter _ o, hbodyExact o]
      exact Val.isSet_cup (hinnerSetOld o) (Val.isSet_set _)
  · intro a b ha hb
    have ha_s : m.tblEntry s a = m.emptyV := hfreeOld a ha
    have hb_s : m.tblEntry s b = m.emptyV := hfreeOld b hb
    obtain ⟨ePr, eUp, hEval, hPre, hUpdFn2, hstate_s, henvFixed, _hshape⟩ :=
      step_env_fixed m s t br a b hrel0 ha hb hupdTbl hfreeS htotal hinj hmap helem hcb
    have hstate : renameState (swapPerm m.sp.gAlloc a b) (m.liftS s) = m.liftS s := by
      simp only [Model.liftS]
      rw [← liftState_rename m.sem.ops (fixesConsts_swapPerm hconsts a b) s, hstate_s]
    have hkeyOther : ∀ o : Fin (sizes gOuter),
        renameVal (swapPerm m.sp.gAlloc a b) (Val.key (A := A) ⟨gOuter, o⟩) =
          Val.key ⟨gOuter, o⟩ := by
      intro o
      rw [Val.rename_key]
      exact congrArg Val.key (swapPerm_toFun_other_sort m.sp.gAlloc a b hgOuter o)
    have helemFix : ∀ o : Fin (sizes gOuter),
        renameVal (swapPerm m.sp.gAlloc a b)
          (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push eUp (Val.key ⟨gOuter, o⟩)) elemExpr) =
          evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push eUp (Val.key ⟨gOuter, o⟩)) elemExpr := by
      intro o
      have henvBody : renameEnv (swapPerm m.sp.gAlloc a b)
          (push eUp (Val.key ⟨gOuter, o⟩)) = push eUp (Val.key ⟨gOuter, o⟩) := by
        rw [renameEnv_push]
        have hu : renameEnv (swapPerm m.sp.gAlloc a b) eUp = eUp := funext henvFixed
        rw [hu, hkeyOther o]
      have he := evalExpr_renameEnv_fixed m.sem.ops (swapPerm m.sp.gAlloc a b)
        (m.liftS s) (push eUp (Val.key ⟨gOuter, o⟩)) hstate henvBody elemExpr
      simpa [evalExpr] using he
    have htval2 : t ef.var = Val.fnConstruct (Val.groupSet (singleMask gOuter))
        (fun v => evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          (push eUp v)
          (.cup (.fnApp (.var (.inl ef.var)) (.localVar 0)) (.setEnum [elemExpr]))) := by
      rw [hUpdFn2 ef.var, hupdShape, hmaskEq, evalExpr_fnConstruct_step, evalExpr_groupSet']
    have hbody2 : ∀ o : Fin (sizes gOuter),
        evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          (push eUp (Val.key ⟨gOuter, o⟩))
          (.cup (.fnApp (.var (.inl ef.var)) (.localVar 0)) (.setEnum [elemExpr])) =
          Val.cup (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩))
            (Val.set [evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
              (push eUp (Val.key ⟨gOuter, o⟩)) elemExpr]) := by
      intro o
      rfl
    have happly2 : ∀ o : Fin (sizes gOuter),
        Val.apply (t ef.var) (Val.key ⟨gOuter, o⟩) =
          Val.cup (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩))
            (Val.set [evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
              (push eUp (Val.key ⟨gOuter, o⟩)) elemExpr]) := by
      intro o
      rw [htval2, val_fnConstruct_groupSet_apply_gen gOuter _ o]
      exact hbody2 o
    have holdFix := hfixAll a b ha_s hb_s
    unfold Model.efFixedAt at holdFix ⊢
    rw [houter] at holdFix
    rw [houter, htval2]
    dsimp only at holdFix ⊢
    refine ⟨val_fnConstruct_groupSet_singleValued_gen gOuter _, ?_, ?_⟩
    · exact val_domain_fnConstruct_groupSet_gen gOuter _
    · intro o
      have hOldO := holdFix.2.2 o
      rw [val_fnConstruct_groupSet_apply_gen gOuter _ o, hbody2 o]
      refine ⟨Val.isSet_cup (hinnerSetOld o) (Val.isSet_set _), fun w hw => ?_⟩
      have hw' := (Val.mem_cup_iff (hinnerSetOld o) (Val.isSet_set _) w).mp hw
      rcases hw' with hwOld | hwNew
      · exact hOldO.2 w hwOld
      · have hwEq : w = evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push eUp (Val.key ⟨gOuter, o⟩)) elemExpr := by
          rw [Val.mem_set_iff] at hwNew
          simpa using hwNew
        rw [hwEq]
        exact helemFix o


/-! ### Section 8 proofs: elemFixedHold preservation (singleAdd1 core) -/

theorem ef_singleAdd1_step {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envUpd : Env sizes A)
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (helem : m.elemFixedHold s)
    (ef : ElemFixedSpec d V) (hefmem : ef ∈ m.sp.elemFixedVars)
    (gOuter : Fin d) (idxDb : Nat) (hgOuter : gOuter ≠ m.sp.gAlloc)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdShape : br.updates ef.var =
      .except (.var (.inl ef.var)) (.localVar idxDb)
        (.cup (.localVar 0) (.setEnum [elemExpr])))
    (houter : ef.outerSort = some gOuter)
    (o : Fin (sizes gOuter))
    (hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.localVar idxDb) = Val.key ⟨gOuter, o⟩)
    (hfreeOld : ∀ l : Fin (sizes m.sp.gAlloc),
      m.tblEntry t l = m.emptyV → m.tblEntry s l = m.emptyV)
    (hstateFix : ∀ (a b : Fin (sizes m.sp.gAlloc))
      (_ha : m.tblEntry t a = m.emptyV) (_hb : m.tblEntry t b = m.emptyV),
      renameState (swapPerm m.sp.gAlloc a b) s = s)
    (henvFix : ∀ (a b : Fin (sizes m.sp.gAlloc))
      ( _ha : m.tblEntry t a = m.emptyV) (_hb : m.tblEntry t b = m.emptyV)
      (i : Nat), renameVal (swapPerm m.sp.gAlloc a b) (envUpd i) = envUpd i)
    (hconsts : constsFreeOfSort m.sp.gAlloc consts = true) :
    m.efTotal t ef ∧
    ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry t a = m.emptyV) (hb : m.tblEntry t b = m.emptyV),
      m.efFixedAt t ef a b ha hb := by
  have htotOld := (helem ef hefmem).1
  unfold Model.efTotal at htotOld
  rw [houter] at htotOld
  have hsvOld : Val.isSingleValuedFn (s ef.var) := htotOld.1
  have hdomOld : Val.domain (s ef.var) = Val.groupSet (singleMask gOuter) := htotOld.2.1
  have hinnerOld : ∀ o' : Fin (sizes gOuter),
      Val.isSet (Val.apply (s ef.var) (Val.key ⟨gOuter, o'⟩)) := htotOld.2.2
  have hmemO : Val.mem (Val.key (A := A) ⟨gOuter, o⟩) (Val.domain (s ef.var)) := by
    rw [hdomOld]
    exact (Val.mem_groupSet_iff (singleMask gOuter) (Val.key (A := A) ⟨gOuter, o⟩)).mpr
      ⟨⟨gOuter, o⟩, by simp [singleMask], rfl⟩
  have hmapsO : Val.mapsTo (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩) (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩)) :=
    Val.mapsTo_of_mem_domain hsvOld hmemO
  have hlkO : Val.fnLookup (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩) = some (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩)) :=
    Val.fnLookup_unique hmapsO (fun w hw => hsvOld.2 _ _ _ hw hmapsO)
  have hrhs : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err) (push envUpd (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩)))
      (.cup (.localVar 0) (.setEnum [elemExpr])) = Val.cup (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩)) (Val.set [(evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err) (push envUpd (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩))) elemExpr)]) := by
    rfl
  have houterEval := eval_except_val m.sem.ops (m.liftS s) (m.liftS s) envUpd
    (.var (.inl ef.var)) (.localVar idxDb) (.cup (.localVar 0) (.setEnum [elemExpr]))
    (bv := s ef.var) (kv := (Val.key (A := A) ⟨gOuter, o⟩)) (old := (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩)))
    (val := Val.cup (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩)) (Val.set [(evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err) (push envUpd (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩))) elemExpr)]))
    (by rfl) hkeyO hsvOld.1 hlkO hrhs
  have htval : t ef.var = Val.update (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩) (Val.cup (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩)) (Val.set [(evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err) (push envUpd (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩))) elemExpr)])) := by
    rw [hupdFn ef.var, hupdShape, houterEval]
    simp only [hsvOld.1, hlkO, ↓reduceIte]
  have hkeyNe : ∀ o' : Fin (sizes gOuter), o' ≠ o →
      Val.key (A := A) ⟨gOuter, o'⟩ ≠ (Val.key (A := A) ⟨gOuter, o⟩) := by
    intro o' hoo heq
    have hk := Val.key_inj heq
    cases hk
    exact hoo rfl
  have happlyNew : ∀ o' : Fin (sizes gOuter),
      (Val.apply (t ef.var) (Val.key ⟨gOuter, o'⟩)) =
        if o' = o then Val.cup (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩)) (Val.set [(evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err) (push envUpd (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩))) elemExpr)])
        else Val.apply (s ef.var) (Val.key ⟨gOuter, o'⟩) := by
    intro o'
    rw [htval]
    by_cases hoo : o' = o
    · subst o'
      rw [Val.apply_update_eq hsvOld hmemO]
      simp
    · have hne := hkeyNe o' hoo
      rw [Val.apply_update_ne hsvOld hne]
      simp [hoo]
  have helemFixed : ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry t a = m.emptyV) (hb : m.tblEntry t b = m.emptyV),
      renameVal (swapPerm m.sp.gAlloc a b) (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err) (push envUpd (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩))) elemExpr) = (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err) (push envUpd (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩))) elemExpr) := by
    intro a b ha hb
    have hstate_s := hstateFix a b ha hb
    have hstate : renameState (swapPerm m.sp.gAlloc a b) (m.liftS s) = m.liftS s := by
      simp only [Model.liftS]
      rw [← liftState_rename m.sem.ops (fixesConsts_swapPerm hconsts a b) s, hstate_s]
    have hkeyFix : renameVal (swapPerm m.sp.gAlloc a b) (Val.key (A := A) ⟨gOuter, o⟩) = (Val.key (A := A) ⟨gOuter, o⟩) := by
      rw [Val.rename_key]
      exact congrArg Val.key (swapPerm_toFun_other_sort m.sp.gAlloc a b hgOuter o)
    have holdInnerFix : renameVal (swapPerm m.sp.gAlloc a b) (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩)) = (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩)) := by
      have hmapFix : renameVal (swapPerm m.sp.gAlloc a b) (s ef.var) = s ef.var := by
        have := congrFun hstate_s ef.var
        simpa [renameState] using this
      have h := Val.apply_rename (swapPerm m.sp.gAlloc a b) (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩)
      rw [hmapFix, hkeyFix] at h
      exact h.symm
    have henvPushFix : renameEnv (swapPerm m.sp.gAlloc a b) (push envUpd (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩))) = (push envUpd (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩))) := by
      simp only [renameEnv_push]
      have hu : renameEnv (swapPerm m.sp.gAlloc a b) envUpd = envUpd := funext (henvFix a b ha hb)
      rw [hu, holdInnerFix]
    have he := evalExpr_renameEnv_fixed m.sem.ops (swapPerm m.sp.gAlloc a b)
      (m.liftS s) (push envUpd (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩))) hstate henvPushFix elemExpr
    simpa [evalExpr] using he
  constructor
  · unfold Model.efTotal
    rw [houter]
    refine ⟨?_, ?_, ?_⟩
    · rw [htval]
      exact Val.isSingleValuedFn_update hsvOld (Val.key (A := A) ⟨gOuter, o⟩) _
    · rw [htval]
      exact (Val.domain_update hsvOld.1 (Val.key (A := A) ⟨gOuter, o⟩) _).trans hdomOld
    · intro o'
      rw [happlyNew o']
      by_cases hoo : o' = o
      · simp only [hoo, ↓reduceIte]
        exact Val.isSet_cup (hinnerOld o) (Val.isSet_set _)
      · simp only [hoo, ↓reduceIte]
        exact hinnerOld o'
  · intro a b ha hb
    have holdFix := (helem ef hefmem).2 a b (hfreeOld a ha) (hfreeOld b hb)
    unfold Model.efFixedAt at holdFix ⊢
    rw [houter] at holdFix
    rw [houter]
    dsimp only at holdFix ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [htval]
      exact Val.isSingleValuedFn_update hsvOld (Val.key (A := A) ⟨gOuter, o⟩) _
    · rw [htval]
      exact (Val.domain_update hsvOld.1 (Val.key (A := A) ⟨gOuter, o⟩) _).trans hdomOld
    · intro o'
      rw [happlyNew o']
      by_cases hoo : o' = o
      · simp only [hoo, ↓reduceIte]
        refine ⟨Val.isSet_cup (hinnerOld o) (Val.isSet_set _), fun w hw => ?_⟩
        have hw' := (Val.mem_cup_iff (hinnerOld o) (Val.isSet_set _) w).mp hw
        rcases hw' with hwOld | hwNew
        · exact (holdFix.2.2 o).2 w hwOld
        · have hwEq : w = (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err) (push envUpd (Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩))) elemExpr) := by
            rw [Val.mem_set_iff] at hwNew
            simpa using hwNew
          rw [hwEq]
          exact helemFixed a b ha hb
      · simp only [hoo, ↓reduceIte]
        exact holdFix.2.2 o'


/-! ### Section 8 proofs: elemFixedHold preservation (singleRem1 core) -/

theorem ef_singleRem1_step {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envUpd : Env sizes A)
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (helem : m.elemFixedHold s)
    (ef : ElemFixedSpec d V) (hefmem : ef ∈ m.sp.elemFixedVars)
    (gOuter : Fin d) (idxDb : Nat)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdShape : br.updates ef.var =
      .except (.var (.inl ef.var)) (.localVar idxDb)
        (.setMinus (.localVar 0) (.setEnum [elemExpr])))
    (houter : ef.outerSort = some gOuter)
    (o : Fin (sizes gOuter))
    (hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.localVar idxDb) = Val.key ⟨gOuter, o⟩)
    (hfreeOld : ∀ l : Fin (sizes m.sp.gAlloc),
      m.tblEntry t l = m.emptyV → m.tblEntry s l = m.emptyV) :
    m.efTotal t ef ∧
    ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry t a = m.emptyV) (hb : m.tblEntry t b = m.emptyV),
      m.efFixedAt t ef a b ha hb := by
  have htotOld := (helem ef hefmem).1
  unfold Model.efTotal at htotOld
  rw [houter] at htotOld
  have hsvOld : Val.isSingleValuedFn (s ef.var) := htotOld.1
  have hdomOld : Val.domain (s ef.var) = Val.groupSet (singleMask gOuter) := htotOld.2.1
  have hinnerOld : ∀ o' : Fin (sizes gOuter),
      Val.isSet (Val.apply (s ef.var) (Val.key ⟨gOuter, o'⟩)) := htotOld.2.2
  have hmemO : Val.mem (Val.key (A := A) ⟨gOuter, o⟩) (Val.domain (s ef.var)) := by
    rw [hdomOld]
    exact (Val.mem_groupSet_iff (singleMask gOuter) (Val.key ⟨gOuter, o⟩)).mpr
      ⟨⟨gOuter, o⟩, by simp [singleMask], rfl⟩
  have hmapsO : Val.mapsTo (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩)
      (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩)) :=
    Val.mapsTo_of_mem_domain hsvOld hmemO
  have hlkO : Val.fnLookup (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩) =
      some (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩)) :=
    Val.fnLookup_unique hmapsO (fun w hw => hsvOld.2 _ _ _ hw hmapsO)
  have hrhs : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      (push envUpd (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩)))
      (.setMinus (.localVar 0) (.setEnum [elemExpr])) =
      Val.setMinus (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩))
        (Val.set [evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          (push envUpd (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩))) elemExpr]) := by
    rfl
  have houterEval := eval_except_val m.sem.ops (m.liftS s) (m.liftS s) envUpd
    (.var (.inl ef.var)) (.localVar idxDb) (.setMinus (.localVar 0) (.setEnum [elemExpr]))
    (bv := s ef.var) (kv := Val.key (A := A) ⟨gOuter, o⟩)
    (old := Val.apply (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩))
    (val := Val.setMinus (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩))
      (Val.set [evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩))) elemExpr]))
    (by rfl) hkeyO hsvOld.1 hlkO hrhs
  have htval : t ef.var = Val.update (s ef.var) (Val.key (A := A) ⟨gOuter, o⟩)
      (Val.setMinus (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩))
        (Val.set [evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          (push envUpd (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩))) elemExpr])) := by
    rw [hupdFn ef.var, hupdShape, houterEval]
    simp only [hsvOld.1, hlkO, ↓reduceIte]
  have hkeyNe : ∀ o' : Fin (sizes gOuter), o' ≠ o →
      Val.key (A := A) ⟨gOuter, o'⟩ ≠ Val.key (A := A) ⟨gOuter, o⟩ := by
    intro o' hoo heq
    have hk := Val.key_inj heq
    cases hk
    exact hoo rfl
  have happlyNew : ∀ o' : Fin (sizes gOuter),
      Val.apply (t ef.var) (Val.key ⟨gOuter, o'⟩) =
        if o' = o then
          Val.setMinus (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩))
            (Val.set [evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
              (push envUpd (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩))) elemExpr])
        else Val.apply (s ef.var) (Val.key ⟨gOuter, o'⟩) := by
    intro o'
    rw [htval]
    by_cases hoo : o' = o
    · subst o'
      rw [Val.apply_update_eq hsvOld hmemO]
      simp
    · rw [Val.apply_update_ne hsvOld (hkeyNe o' hoo)]
      simp [hoo]
  constructor
  · unfold Model.efTotal
    rw [houter]
    refine ⟨?_, ?_, ?_⟩
    · rw [htval]
      exact Val.isSingleValuedFn_update hsvOld (Val.key (A := A) ⟨gOuter, o⟩) _
    · rw [htval]
      exact (Val.domain_update hsvOld.1 (Val.key (A := A) ⟨gOuter, o⟩) _).trans hdomOld
    · intro o'
      rw [happlyNew o']
      by_cases hoo : o' = o
      · simp only [hoo, ↓reduceIte]
        exact isSet_setMinus_single _ _ (hinnerOld o)
      · simp only [hoo, ↓reduceIte]
        exact hinnerOld o'
  · intro a b ha hb
    have holdFix := (helem ef hefmem).2 a b (hfreeOld a ha) (hfreeOld b hb)
    unfold Model.efFixedAt at holdFix ⊢
    rw [houter] at holdFix
    rw [houter]
    dsimp only at holdFix ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [htval]
      exact Val.isSingleValuedFn_update hsvOld (Val.key (A := A) ⟨gOuter, o⟩) _
    · rw [htval]
      exact (Val.domain_update hsvOld.1 (Val.key (A := A) ⟨gOuter, o⟩) _).trans hdomOld
    · intro o'
      rw [happlyNew o']
      by_cases hoo : o' = o
      · simp only [hoo, ↓reduceIte]
        refine ⟨isSet_setMinus_single _ _ (hinnerOld o), fun w hw => ?_⟩
        have hwOld := ((mem_setMinus_single
          (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩))
          (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push envUpd (Val.apply (s ef.var) (Val.key ⟨gOuter, o⟩))) elemExpr) w).mp hw).1
        exact (holdFix.2.2 o).2 w hwOld
      · simp only [hoo, ↓reduceIte]
        exact holdFix.2.2 o'


/-! ### Section 8 proofs: singleAdd1/singleRem1 wrappers and step_elemFixedHold -/

theorem isBoundOfSort_lt {d cLen : Nat} {V : Type}
    {bounds : List (StepBound d cLen V)} {g : Fin d} {idx : Nat}
    (h : isBoundOfSort bounds g idx = true) : idx < bounds.length := by
  by_cases hlt : idx < bounds.length
  · exact hlt
  · exfalso
    have hf : isBoundOfSort bounds g idx = false := by
      unfold isBoundOfSort
      simp [hlt]
    rw [hf] at h
    exact Bool.noConfusion h

theorem ef_singleAdd1_full {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (hrel : m.StepBranchRel s t br)
    (hupdTbl : (match br.allocVal with
      | none => exprEqb (br.updates m.sp.tblVar) (.var (.inl m.sp.tblVar))
      | some vExpr => exprNeqAtom m.sp.emptyAtom br.preGuard vExpr &&
          exprEqb (br.updates m.sp.tblVar)
            (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr))) = true)
    (hfreeS : m.freeSwap s) (htotal : m.tblTotal s) (hinj : m.tblInj s)
    (hmap : m.mapDefaultsHold s) (helem : m.elemFixedHold s)
    (hconsts : constsFreeOfSort m.sp.gAlloc consts = true)
    (hcb : checkStepBounds m.sp.gAlloc m.sp.tblVar m.sp.emptyAtom m.sp.mapDefaults
      m.sp.elemFixedVars br = true)
    (ef : ElemFixedSpec d V) (hefmem : ef ∈ m.sp.elemFixedVars)
    (gOuter : Fin d) (idxDb : Nat) (hgOuter : gOuter ≠ m.sp.gAlloc)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdShape : br.updates ef.var =
      .except (.var (.inl ef.var)) (.localVar idxDb)
        (.cup (.localVar 0) (.setEnum [elemExpr])))
    (houter : ef.outerSort = some gOuter)
    (hidxcond : (if br.allocVal.isSome = true then 1 else 0) ≤ idxDb)
    (hbound : isBoundOfSort br.bounds gOuter
      (idxDb - (if br.allocVal.isSome = true then 1 else 0)) = true) :
    m.efTotal t ef ∧
    ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry t a = m.emptyV) (hb : m.tblEntry t b = m.emptyV),
      m.efFixedAt t ef a b ha hb := by
  have hfreeOld := step_freeOld m s t br hrel hupdTbl htotal
  have hstateFix : ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry t a = m.emptyV) (hb : m.tblEntry t b = m.emptyV),
      renameState (swapPerm m.sp.gAlloc a b) s = s := by
    intro a b ha hb
    exact funext (hfreeS a b (hfreeOld a ha) (hfreeOld b hb))
  cases halloc : br.allocVal with
  | none =>
    simp only [halloc] at hupdTbl
    obtain ⟨envPre, envUpd, hbounds, hpre, henvUpd, hpost, hupdFn, htblEq⟩ :=
      step_none_tbl_update m s t br hrel halloc hupdTbl
    have hidxJoin : (if br.allocVal.isSome = true then 1 else 0) = 0 := by
      simp [halloc]
    rw [hidxJoin] at hidxcond hbound
    simp only [Nat.sub_zero] at hbound
    have hidxlt : idxDb < br.bounds.length := isBoundOfSort_lt hbound
    obtain ⟨o, ho⟩ := isBoundOfSort_value m s hbounds hidxlt hbound
    have hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        envUpd (.localVar idxDb) = Val.key ⟨gOuter, o⟩ := by
      simp only [evalExprRec]
      rw [henvUpd]
      exact ho
    have henvFix : ∀ (a b : Fin (sizes m.sp.gAlloc))
        (ha : m.tblEntry t a = m.emptyV) (hb : m.tblEntry t b = m.emptyV)
        (i : Nat), renameVal (swapPerm m.sp.gAlloc a b) (envUpd i) = envUpd i := by
      intro a b ha hb i
      have ha_s := hfreeOld a ha
      have hb_s := hfreeOld b hb
      have hpreFixed := branch_env_fixed m s a b ha_s hb_s br envPre hbounds hpre hcb
        hfreeS htotal hinj hmap helem
      rw [henvUpd]
      exact hpreFixed i
    exact ef_singleAdd1_step m s t br envUpd hupdFn helem ef hefmem gOuter idxDb hgOuter
      elemExpr hupdShape houter o hkeyO hfreeOld hstateFix henvFix hconsts
  | some vExpr =>
    have hupdTbl' := hupdTbl
    simp only [halloc, Bool.and_eq_true] at hupdTbl'
    rcases hupdTbl' with ⟨hne, hupdEq⟩
    obtain ⟨envPre, envUpd, k, vVal, hbounds, hpre, hvdef, hvne, hkalloc,
      henvUpd, hpost, hupdFn, htbl⟩ :=
      step_some_tbl_update m s t br vExpr hrel halloc hne hupdEq htotal
    have hidxJoin : (if br.allocVal.isSome = true then 1 else 0) = 1 := by
      simp [halloc]
    rw [hidxJoin] at hidxcond hbound
    have hidxSub : idxDb - 1 + 1 = idxDb := Nat.sub_add_cancel hidxcond
    have hidxlt : idxDb - 1 < br.bounds.length := isBoundOfSort_lt hbound
    obtain ⟨o, ho⟩ := isBoundOfSort_value m s hbounds hidxlt hbound
    have hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        envUpd (.localVar idxDb) = Val.key ⟨gOuter, o⟩ := by
      simp only [evalExprRec]
      rw [henvUpd]
      have hpush : push envPre (m.keyV k) idxDb = envPre (idxDb - 1) := by
        have := congrArg (fun n => push envPre (m.keyV k) n) hidxSub
        simpa [push] using this.symm
      rw [hpush]
      exact ho
    have henvFix : ∀ (a b : Fin (sizes m.sp.gAlloc))
        (ha : m.tblEntry t a = m.emptyV) (hb : m.tblEntry t b = m.emptyV)
        (i : Nat), renameVal (swapPerm m.sp.gAlloc a b) (envUpd i) = envUpd i := by
      intro a b ha hb i
      have ha_s := hfreeOld a ha
      have hb_s := hfreeOld b hb
      have hpreFixed := branch_env_fixed m s a b ha_s hb_s br envPre hbounds hpre hcb
        hfreeS htotal hinj hmap helem
      obtain ⟨ha_ne_k, _⟩ := table_update_old_entry_empty m s t k vVal htotal htbl hvne ha
      obtain ⟨hb_ne_k, _⟩ := table_update_old_entry_empty m s t k vVal htotal htbl hvne hb
      have hk_ne_a : k ≠ a := fun h => ha_ne_k h.symm
      have hk_ne_b : k ≠ b := fun h => hb_ne_k h.symm
      have hkeyFixed : renameVal (swapPerm m.sp.gAlloc a b) (m.keyV k) = m.keyV k := by
        rw [Model.keyV, Val.rename_key]
        have hka : (⟨m.sp.gAlloc, k⟩ : Key sizes) ≠ ⟨m.sp.gAlloc, a⟩ := by
          intro heq; apply hk_ne_a; cases heq; rfl
        have hkb : (⟨m.sp.gAlloc, k⟩ : Key sizes) ≠ ⟨m.sp.gAlloc, b⟩ := by
          intro heq; apply hk_ne_b; cases heq; rfl
        exact congrArg Val.key (swapPerm_toFun_key_ne m.sp.gAlloc a b
          ⟨m.sp.gAlloc, k⟩ hka hkb)
      rw [henvUpd]
      cases i with
      | zero => simpa [push] using hkeyFixed
      | succ j => simpa [push] using hpreFixed j
    exact ef_singleAdd1_step m s t br envUpd hupdFn helem ef hefmem gOuter idxDb hgOuter
      elemExpr hupdShape houter o hkeyO hfreeOld hstateFix henvFix hconsts

theorem ef_singleRem1_full {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (hrel : m.StepBranchRel s t br)
    (hupdTbl : (match br.allocVal with
      | none => exprEqb (br.updates m.sp.tblVar) (.var (.inl m.sp.tblVar))
      | some vExpr => exprNeqAtom m.sp.emptyAtom br.preGuard vExpr &&
          exprEqb (br.updates m.sp.tblVar)
            (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr))) = true)
    (htotal : m.tblTotal s) (helem : m.elemFixedHold s)
    (ef : ElemFixedSpec d V) (hefmem : ef ∈ m.sp.elemFixedVars)
    (gOuter : Fin d) (idxDb : Nat)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdShape : br.updates ef.var =
      .except (.var (.inl ef.var)) (.localVar idxDb)
        (.setMinus (.localVar 0) (.setEnum [elemExpr])))
    (houter : ef.outerSort = some gOuter)
    (hidxcond : (if br.allocVal.isSome = true then 1 else 0) ≤ idxDb)
    (hbound : isBoundOfSort br.bounds gOuter
      (idxDb - (if br.allocVal.isSome = true then 1 else 0)) = true) :
    m.efTotal t ef ∧
    ∀ (a b : Fin (sizes m.sp.gAlloc))
      (ha : m.tblEntry t a = m.emptyV) (hb : m.tblEntry t b = m.emptyV),
      m.efFixedAt t ef a b ha hb := by
  have hfreeOld := step_freeOld m s t br hrel hupdTbl htotal
  cases halloc : br.allocVal with
  | none =>
    simp only [halloc] at hupdTbl
    obtain ⟨envPre, envUpd, hbounds, hpre, henvUpd, hpost, hupdFn, htblEq⟩ :=
      step_none_tbl_update m s t br hrel halloc hupdTbl
    have hidxJoin : (if br.allocVal.isSome = true then 1 else 0) = 0 := by
      simp [halloc]
    rw [hidxJoin] at hidxcond hbound
    simp only [Nat.sub_zero] at hbound
    have hidxlt : idxDb < br.bounds.length := isBoundOfSort_lt hbound
    obtain ⟨o, ho⟩ := isBoundOfSort_value m s hbounds hidxlt hbound
    have hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        envUpd (.localVar idxDb) = Val.key ⟨gOuter, o⟩ := by
      simp only [evalExprRec]
      rw [henvUpd]
      exact ho
    exact ef_singleRem1_step m s t br envUpd hupdFn helem ef hefmem gOuter idxDb
      elemExpr hupdShape houter o hkeyO hfreeOld
  | some vExpr =>
    have hupdTbl' := hupdTbl
    simp only [halloc, Bool.and_eq_true] at hupdTbl'
    rcases hupdTbl' with ⟨hne, hupdEq⟩
    obtain ⟨envPre, envUpd, k, vVal, hbounds, hpre, hvdef, hvne, hkalloc,
      henvUpd, hpost, hupdFn, htbl⟩ :=
      step_some_tbl_update m s t br vExpr hrel halloc hne hupdEq htotal
    have hidxJoin : (if br.allocVal.isSome = true then 1 else 0) = 1 := by
      simp [halloc]
    rw [hidxJoin] at hidxcond hbound
    have hidxSub : idxDb - 1 + 1 = idxDb := Nat.sub_add_cancel hidxcond
    have hidxlt : idxDb - 1 < br.bounds.length := isBoundOfSort_lt hbound
    obtain ⟨o, ho⟩ := isBoundOfSort_value m s hbounds hidxlt hbound
    have hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        envUpd (.localVar idxDb) = Val.key ⟨gOuter, o⟩ := by
      simp only [evalExprRec]
      rw [henvUpd]
      have hpush : push envPre (m.keyV k) idxDb = envPre (idxDb - 1) := by
        have := congrArg (fun n => push envPre (m.keyV k) n) hidxSub
        simpa [push] using this.symm
      rw [hpush]
      exact ho
    exact ef_singleRem1_step m s t br envUpd hupdFn helem ef hefmem gOuter idxDb
      elemExpr hupdShape houter o hkeyO hfreeOld

theorem step_elemFixedHold {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (hrel : m.StepBranchRel s t br)
    (hupdTbl : (match br.allocVal with
      | none => exprEqb (br.updates m.sp.tblVar) (.var (.inl m.sp.tblVar))
      | some vExpr => exprNeqAtom m.sp.emptyAtom br.preGuard vExpr &&
          exprEqb (br.updates m.sp.tblVar)
            (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr))) = true)
    (hfreeS : m.freeSwap s) (htotal : m.tblTotal s) (hinj : m.tblInj s)
    (hmap : m.mapDefaultsHold s) (helem : m.elemFixedHold s)
    (hconsts : constsFreeOfSort m.sp.gAlloc consts = true)
    (hcb : checkStepBounds m.sp.gAlloc m.sp.tblVar m.sp.emptyAtom m.sp.mapDefaults
      m.sp.elemFixedVars br = true)
    (hclass : ∀ ef ∈ m.sp.elemFixedVars, (classifySetUpd ef.var ef.outerSort
      br.allocVal.isSome br.bounds (br.updates ef.var)).isSome = true)
    (hnoAllocOuter : ∀ (ef : ElemFixedSpec d V), ef ∈ m.sp.elemFixedVars →
      ∀ g : Fin d, ef.outerSort = some g → g ≠ m.sp.gAlloc) :
    m.elemFixedHold t := by
  intro ef hefmem
  have hcl := hclass ef hefmem
  obtain ⟨kind, hkind⟩ : ∃ kind, classifySetUpd ef.var ef.outerSort
      br.allocVal.isSome br.bounds (br.updates ef.var) = some kind := by
    cases h : classifySetUpd ef.var ef.outerSort br.allocVal.isSome br.bounds (br.updates ef.var) with
    | none => simp [h] at hcl
    | some k => exact ⟨k, rfl⟩
  have hfreeOld := step_freeOld m s t br hrel hupdTbl htotal
  have hrelCopy := hrel
  unfold Model.StepBranchRel at hrelCopy
  rcases hrelCopy with ⟨envPre, envUpd, hbounds, hpre, ha0, hpost, hupdFn⟩
  cases kind with
  | unchanged =>
    have hupdEq := classifySetUpd_unchanged hkind
    have hpres := ef_unchanged_preserved m s t br envUpd ef hupdFn hupdEq hfreeOld
      (helem ef hefmem).1 (helem ef hefmem).2
    exact hpres
  | add0 elemExpr =>
    obtain ⟨houter, v, hupdShape, hv⟩ := classifySetUpd_add0 hkind
    subst v
    exact ef_add0_step m s t br hrel hupdTbl hfreeS htotal hinj hmap helem hconsts hcb
      ef hefmem elemExpr hupdShape houter
  | rem0 elemExpr =>
    obtain ⟨houter, v, hupdShape, hv⟩ := classifySetUpd_rem0 hkind
    subst v
    exact ef_rem0_step_full m s t br envUpd hupdFn helem ef hefmem elemExpr
      hupdShape houter hfreeOld
  | broadcastAdd1 gOuter elemExpr =>
    obtain ⟨houter, msk, v, hupdShape, hmask, hv⟩ :=
      classifySetUpd_broadcastAdd1 hkind
    subst v
    have hgOuter := hnoAllocOuter ef hefmem gOuter houter
    exact ef_broadcastAdd1_step m s t br hrel hupdTbl hfreeS htotal hinj hmap helem
      hconsts hcb ef hefmem gOuter msk hgOuter elemExpr hupdShape hmask houter
  | singleAdd1 idx elemExpr =>
    obtain ⟨gOuter, v1, idxDb, houter, hupdShape, hv1, hidxcond, hbound, hidxeq⟩ :=
      classifySetUpd_singleAdd1 hkind
    subst v1
    have hgOuter := hnoAllocOuter ef hefmem gOuter houter
    exact ef_singleAdd1_full m s t br hrel hupdTbl hfreeS htotal hinj hmap helem
      hconsts hcb ef hefmem gOuter idxDb hgOuter elemExpr hupdShape houter hidxcond hbound
  | singleRem1 idx elemExpr =>
    obtain ⟨gOuter, v1, idxDb, houter, hupdShape, hv1, hidxcond, hbound, hidxeq⟩ :=
      classifySetUpd_singleRem1 hkind
    subst v1
    exact ef_singleRem1_full m s t br hrel hupdTbl htotal helem ef hefmem gOuter idxDb
      elemExpr hupdShape houter hidxcond hbound


/-! ### Section 8 proofs: witness extraction wrappers and shifted-env evaluation -/

theorem exprExtractsTo_sound_ext {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [DecidableEq V] [HasNatAtom A] {c : Nat}
    (sem : Semantics d sizes A) (s t : State (ExtVar V c) sizes A) (env : Env sizes A)
    (path : List Nat) (e target : Expr d (ExtVar V c))
    (h : @exprExtractsTo d (ExtVar V c)
      (@Sum.instBEq V (Fin c) inferInstance inferInstance) e path target = true) :
    applyPathVal sem.ops (evalExpr sem.ops s t env e) path = evalExpr sem.ops s t env target := by
  rw [← instBEq_ext_eq2] at h
  exact @exprExtractsTo_sound d sizes (ExtVar V c) A inferInstance inferInstance sem s t env
    path e target h

theorem formProvesEq_sound_ext {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [DecidableEq V] [HasNatAtom A] {c : Nat}
    (ops : AtomOps A) (s t : State (ExtVar V c) sizes A) (env : Env sizes A)
    (lhs rhs : Expr d (ExtVar V c)) {f : Form d (ExtVar V c)}
    (hp : @formProvesEq d (ExtVar V c)
      (@Sum.instBEq V (Fin c) inferInstance inferInstance) lhs rhs f = true)
    (hf : evalForm ops s t env f) :
    evalExpr ops s t env lhs = evalExpr ops s t env rhs := by
  rw [← instBEq_ext_eq2] at hp
  exact @formProvesEq_sound d sizes (ExtVar V c) A inferInstance inferInstance ops s t env
    lhs rhs f hp hf

theorem eval_shiftForm_push1 {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A) (a : Val sizes A)
    (f : Form d V) :
    evalForm ops s t (push env a) (shiftForm 1 f) ↔ evalForm ops s t env f := by
  unfold shiftForm evalForm
  apply shiftFormAux_eval ops s t (fun _ => Val.err) 1 0 env (push env a)
  intro i
  simp only [Nat.not_lt_zero, ↓reduceIte]
  simp [push]

theorem eval_shiftForm_push2 {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A)
    (a b : Val sizes A) (f : Form d V) :
    evalForm ops s t (push (push env a) b) (shiftForm 2 f) ↔ evalForm ops s t env f := by
  unfold shiftForm evalForm
  apply shiftFormAux_eval ops s t (fun _ => Val.err) 2 0 env (push (push env a) b)
  intro i
  simp only [Nat.not_lt_zero, ↓reduceIte]
  have hi : i + 2 = (i + 1) + 1 := by omega
  rw [hi]
  simp [push]

theorem eval_shiftForm_push3 {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A)
    (a b c : Val sizes A) (f : Form d V) :
    evalForm ops s t (push (push (push env a) b) c) (shiftForm 3 f) ↔
      evalForm ops s t env f := by
  unfold shiftForm evalForm
  apply shiftFormAux_eval ops s t (fun _ => Val.err) 3 0 env (push (push (push env a) b) c)
  intro i
  simp only [Nat.not_lt_zero, ↓reduceIte]
  have hi : i + 3 = ((i + 1) + 1) + 1 := by omega
  rw [hi]
  simp [push]

theorem eval_shiftExpr_push3 {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A)
    (a b c : Val sizes A) (e : Expr d V) :
    evalExpr ops s t (push (push (push env a) b) c) (shiftExpr 3 e) =
      evalExpr ops s t env e := by
  unfold shiftExpr evalExpr
  apply shiftExprAux_eval ops s t (fun _ => Val.err) 3 0 env (push (push (push env a) b) c)
  intro i
  simp only [Nat.not_lt_zero, ↓reduceIte]
  have hi : i + 3 = ((i + 1) + 1) + 1 := by omega
  rw [hi]
  simp [push]


/-! ### Section 8 proofs: fresh map-entry sentinel values -/

theorem mapEntryFlat_fresh_sentinel {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s : State V sizes A)
    (md : MapDefaultSpec d V) (v : V) (sent : Nat)
    (hmdmem : md ∈ m.sp.mapDefaults) (hvar : md.var = v)
    (houter : md.outerSort = none) (hdef : md.defaultAtom = sent)
    (hmap : m.mapDefaultsHold s) {k : Fin (sizes m.sp.gAlloc)}
    (hfree : m.tblEntry s k = m.emptyV) :
    m.mapEntryFlat s v k = Val.atom (m.sem.ops.atomVal sent) := by
  have hat := (hmap md hmdmem).2 k hfree
  unfold Model.mdAtKey at hat
  rw [houter] at hat
  unfold Model.mapEntryFlat
  rw [← hvar]
  rw [hat]
  unfold Model.mapDefaultAtom
  rw [hdef]

theorem mapEntryOuter_fresh_sentinel {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s : State V sizes A)
    (md : MapDefaultSpec d V) (v : V) (sent : Nat) (gO : Fin d)
    (hmdmem : md ∈ m.sp.mapDefaults) (hvar : md.var = v)
    (houter : md.outerSort = some gO) (hdef : md.defaultAtom = sent)
    (hmap : m.mapDefaultsHold s) {k : Fin (sizes m.sp.gAlloc)}
    (hfree : m.tblEntry s k = m.emptyV) (o : Fin (sizes gO)) :
    m.mapEntryOuter s v (gO := gO) o k = Val.atom (m.sem.ops.atomVal sent) := by
  have hat := (hmap md hmdmem).2 k hfree
  unfold Model.mdAtKey at hat
  rw [houter] at hat
  unfold Model.mapEntryOuter
  rw [← hvar]
  rw [hat o]
  unfold Model.mapDefaultAtom
  rw [hdef]


/-! ### Section 8 proofs: witness map soundness (unchanged maps) -/

theorem mapWitnessSound_unchanged {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envUpd : Env sizes A)
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (mv : V) (outer : Option (Fin d)) (valPath : List Nat) (sent : Nat)
    (hupd : exprEqb (br.updates mv) (.var (.inl mv)) = true)
    (htblT : t m.sp.tblVar = s m.sp.tblVar ∨
      ∃ (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A),
        t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal ∧ vVal ≠ m.emptyV ∧
        (m.tblEntry s k = vVal ∨
          (m.tblEntry s k = m.emptyV ∧
            ∀ k' : Fin (sizes m.sp.gAlloc), m.tblEntry s k' ≠ vVal)))
    (htotal : m.tblTotal s) (hmapHold : m.mapDefaultsHold s)
    (md : MapDefaultSpec d V) (hmdmem : md ∈ m.sp.mapDefaults) (hvar : md.var = mv)
    (houter : md.outerSort = outer) (hdef : md.defaultAtom = sent)
    (hsound : m.witnessMapSound s mv outer valPath sent) :
    m.witnessMapSound t mv outer valPath sent := by
  have hupdEq : br.updates mv = .var (.inl mv) :=
    exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hupd
  have htval : t mv = s mv := by
    rw [hupdFn mv, hupdEq]
    rfl
  have hmem : ∀ k : Fin (sizes m.sp.gAlloc),
      Val.mem (m.keyV k) (Val.domain (s m.sp.tblVar)) := by
    intro k
    rw [htotal.2]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
      ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩
  have hmapEntry_t : ∀ k, m.mapEntryFlat t mv k = m.mapEntryFlat s mv k := by
    intro k
    unfold Model.mapEntryFlat
    rw [htval]
  have hmapEntryOuter_t : ∀ {g : Fin d} (o : Fin (sizes g)) (k : Fin (sizes m.sp.gAlloc)),
      m.mapEntryOuter t mv (gO := g) o k = m.mapEntryOuter s mv (gO := g) o k := by
    intro g o k
    unfold Model.mapEntryOuter
    rw [htval]
  cases outer with
  | none =>
    intro k
    dsimp only
    intro hne
    have hne_s : m.mapEntryFlat s mv k ≠ Val.atom (m.sem.ops.atomVal sent) := by
      rwa [hmapEntry_t k] at hne
    rcases htblT with heq | ⟨k0, vVal, hup, hvne, hcases⟩
    · have htEq : m.tblEntry t k = m.tblEntry s k := by
        unfold Model.tblEntry
        rw [heq]
      rw [htEq, hmapEntry_t k]
      exact hsound k hne_s
    · by_cases hkk : k = k0
      · subst hkk
        rcases hcases with hhit | ⟨hfree, _⟩
        · have hnew : m.tblEntry t k = vVal := by
            unfold Model.tblEntry
            rw [hup]
            simpa [Model.keyV] using Val.apply_update_eq htotal.1 (hmem k) vVal
          have hold := hsound k hne_s
          rw [hnew, hmapEntry_t k]
          rw [← hold, hhit]
        · exfalso
          have hsent := mapEntryFlat_fresh_sentinel m s md mv sent hmdmem hvar
            houter hdef hmapHold hfree
          exact hne_s hsent
      · have htEq : m.tblEntry t k = m.tblEntry s k := by
          unfold Model.tblEntry
          rw [hup]
          simp only [Model.keyV]
          exact Val.apply_update_ne htotal.1 (by
            intro heq
            apply hkk
            exact keyV_inj (by simpa [Model.keyV] using heq)) vVal
        rw [htEq, hmapEntry_t k]
        exact hsound k hne_s
  | some gO =>
    intro o k
    dsimp only
    intro hne
    have hne_s : m.mapEntryOuter s mv (gO := gO) o k ≠ Val.atom (m.sem.ops.atomVal sent) := by
      rwa [hmapEntryOuter_t (g := gO) o k] at hne
    rcases htblT with heq | ⟨k0, vVal, hup, hvne, hcases⟩
    · have htEq : m.tblEntry t k = m.tblEntry s k := by
        unfold Model.tblEntry
        rw [heq]
      rw [htEq, hmapEntryOuter_t (g := gO) o k]
      exact hsound o k hne_s
    · by_cases hkk : k = k0
      · subst hkk
        rcases hcases with hhit | ⟨hfree, _⟩
        · have hnew : m.tblEntry t k = vVal := by
            unfold Model.tblEntry
            rw [hup]
            simpa [Model.keyV] using Val.apply_update_eq htotal.1 (hmem k) vVal
          have hold := hsound o k hne_s
          rw [hnew, hmapEntryOuter_t (g := gO) o k]
          rw [← hold, hhit]
        · exfalso
          have hsent := mapEntryOuter_fresh_sentinel m s md mv sent gO hmdmem hvar
            houter hdef hmapHold hfree o
          exact hne_s hsent
      · have htEq : m.tblEntry t k = m.tblEntry s k := by
          unfold Model.tblEntry
          rw [hup]
          simp only [Model.keyV]
          exact Val.apply_update_ne htotal.1 (by
            intro heq
            apply hkk
            exact keyV_inj (by simpa [Model.keyV] using heq)) vVal
        rw [htEq, hmapEntryOuter_t (g := gO) o k]
        exact hsound o k hne_s


/-! ### Section 8 proofs: witness map has-preservation (unchanged maps) -/

theorem witnessMapHas_unchanged {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envUpd : Env sizes A)
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (mv : V) (outer : Option (Fin d)) (valPath : List Nat) (sent : Nat)
    (hupd : exprEqb (br.updates mv) (.var (.inl mv)) = true)
    (htblT : t m.sp.tblVar = s m.sp.tblVar ∨
      ∃ (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A),
        t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal ∧ vVal ≠ m.emptyV ∧
        (m.tblEntry s k = vVal ∨
          (m.tblEntry s k = m.emptyV ∧
            ∀ k' : Fin (sizes m.sp.gAlloc), m.tblEntry s k' ≠ vVal)))
    (htotal : m.tblTotal s) (hmapHold : m.mapDefaultsHold s)
    (md : MapDefaultSpec d V) (hmdmem : md ∈ m.sp.mapDefaults) (hvar : md.var = mv)
    (houter : md.outerSort = outer) (hdef : md.defaultAtom = sent)
    {k : Fin (sizes m.sp.gAlloc)}
    (hhas : m.witnessMapHas s mv outer valPath sent k) :
    m.witnessMapHas t mv outer valPath sent k := by
  have hupdEq : br.updates mv = .var (.inl mv) :=
    exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hupd
  have htval : t mv = s mv := by
    rw [hupdFn mv, hupdEq]
    rfl
  have hmapE : ∀ k' : Fin (sizes m.sp.gAlloc),
      m.mapEntryFlat t mv k' = m.mapEntryFlat s mv k' := by
    intro k'
    unfold Model.mapEntryFlat
    rw [htval]
  have hmapO : ∀ {g : Fin d} (o : Fin (sizes g)) (k' : Fin (sizes m.sp.gAlloc)),
      m.mapEntryOuter t mv (gO := g) o k' = m.mapEntryOuter s mv (gO := g) o k' := by
    intro g o k'
    unfold Model.mapEntryOuter
    rw [htval]
  have hmem : ∀ k' : Fin (sizes m.sp.gAlloc),
      Val.mem (m.keyV k') (Val.domain (s m.sp.tblVar)) := by
    intro k'
    rw [htotal.2]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k')).mpr
      ⟨⟨m.sp.gAlloc, k'⟩, by simp [singleMask], rfl⟩
  cases outer with
  | none =>
    unfold Model.witnessMapHas
    dsimp only
    rcases htblT with heq | ⟨k0, vVal, hup, hvne, hcases⟩
    · rcases hhas with ⟨hne, hval⟩
      refine ⟨?_, ?_⟩
      · simpa [Model.mapEntryFlat, htval] using hne
      · rw [hmapE k, hval]
        unfold Model.tblEntry
        rw [heq]
    · by_cases hkk : k = k0
      · subst hkk
        rcases hcases with hhit | ⟨hfree, _⟩
        · rcases hhas with ⟨hne, hval⟩
          have hnew : m.tblEntry t k = vVal := by
            unfold Model.tblEntry
            rw [hup]
            simpa [Model.keyV] using Val.apply_update_eq htotal.1 (hmem k) vVal
          refine ⟨?_, ?_⟩
          · simpa [Model.mapEntryFlat, htval] using hne
          · rw [hmapE k, hval, hhit, hnew]
        · exfalso
          rcases hhas with ⟨hne, _⟩
          have hne_s : m.mapEntryFlat s mv k ≠ Val.atom (m.sem.ops.atomVal sent) := by
            simpa [Model.mapEntryFlat, htval] using hne
          have hsent := mapEntryFlat_fresh_sentinel m s md mv sent hmdmem hvar
            houter hdef hmapHold hfree
          exact hne_s hsent
      · rcases hhas with ⟨hne, hval⟩
        have htEq : m.tblEntry t k = m.tblEntry s k := by
          unfold Model.tblEntry
          rw [hup]
          simp only [Model.keyV]
          exact Val.apply_update_ne htotal.1 (by
            intro heq; apply hkk; exact keyV_inj (by simpa [Model.keyV] using heq)) vVal
        refine ⟨?_, ?_⟩
        · simpa [Model.mapEntryFlat, htval] using hne
        · rw [hmapE k, hval, htEq]
  | some gO =>
    unfold Model.witnessMapHas
    dsimp only
    rcases hhas with ⟨o, hne, hval⟩
    refine ⟨o, ?_, ?_⟩
    · simpa [Model.mapEntryOuter, htval] using hne
    · rcases htblT with heq | ⟨k0, vVal, hup, hvne, hcases⟩
      · rw [hmapO (g := gO) o k, hval]
        unfold Model.tblEntry
        rw [heq]
      · by_cases hkk : k = k0
        · subst hkk
          rcases hcases with hhit | ⟨hfree, _⟩
          · have hnew : m.tblEntry t k = vVal := by
              unfold Model.tblEntry
              rw [hup]
              simpa [Model.keyV] using Val.apply_update_eq htotal.1 (hmem k) vVal
            rw [hmapO (g := gO) o k, hval, hhit, hnew]
          · exfalso
            have hne_s : m.mapEntryOuter s mv (gO := gO) o k ≠
                Val.atom (m.sem.ops.atomVal sent) := by
              simpa [Model.mapEntryOuter, htval] using hne
            have hsent := mapEntryOuter_fresh_sentinel m s md mv sent gO hmdmem hvar
              houter hdef hmapHold hfree o
            exact hne_s hsent
        · have htEq : m.tblEntry t k = m.tblEntry s k := by
            unfold Model.tblEntry
            rw [hup]
            simp only [Model.keyV]
            exact Val.apply_update_ne htotal.1 (by
              intro heq; apply hkk; exact keyV_inj (by simpa [Model.keyV] using heq)) vVal
          rw [hmapO (g := gO) o k, hval, htEq]


/-! ### Section 8 proofs: witness map soundness (single0) -/

theorem mapWitnessSound_single0 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (mv : V) (valPath : List Nat) (sent : Nat)
    (valExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hpre : evalForm m.sem.ops (m.liftS s) (m.liftS s) envPre br.preGuard)
    (hpost : evalForm m.sem.ops (m.liftS s) (m.liftS s) envUpd br.postGuard)
    (hupdShape : br.updates mv =
      .except (.var (.inl mv)) (.localVar 0) valExpr)
    (hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = none ∧
      m.mdTotal s md)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s)
    (hExtract : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      valExpr valPath (shiftExpr 2 vExpr) = true)
    (hGuardNeq : @exprNeqAtom d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      sent (.conj (shiftForm 2 br.preGuard) (shiftForm 1 br.postGuard)) valExpr = true)
    (hsound : m.witnessMapSound s mv none valPath sent) :
    m.witnessMapSound t mv none valPath sent := by
  obtain ⟨md, hmdmem, hvar, houterMd, hmdTotal⟩ := hTotal
  have hupdExpr : br.updates mv =
      .except (.var (.inl mv)) (.localVar 0) valExpr := hupdShape
  have htotOld := hmdTotal
  unfold Model.mdTotal at htotOld
  rw [houterMd] at htotOld
  have hsvMap : Val.isSingleValuedFn (s md.var) := htotOld.1
  have hdomMap : Val.domain (s md.var) = Val.groupSet (singleMask m.sp.gAlloc) := htotOld.2
  have hsvMapV : Val.isSingleValuedFn (s mv) := by simpa [hvar] using hsvMap
  have hdomMapV : Val.domain (s mv) = Val.groupSet (singleMask m.sp.gAlloc) := by
    simpa [hvar] using hdomMap
  have hmemK : Val.mem (m.keyV k) (Val.domain (s mv)) := by
    rw [hdomMapV]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
      ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩
  have hmapsK : Val.mapsTo (s mv) (m.keyV k) (Val.apply (s mv) (m.keyV k)) :=
    Val.mapsTo_of_mem_domain hsvMapV hmemK
  have hlkK := Val.fnLookup_unique hmapsK (fun w hw => hsvMapV.2 _ _ _ hw hmapsK)
  let oldVal := Val.apply (s mv) (m.keyV k)
  let envRHS := push envUpd oldVal
  let val := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err) envRHS valExpr
  have hbase : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.var (.inl mv)) = s mv := by rfl
  have hkey : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.localVar 0) = m.keyV k := by
    rw [henvUpd]
    rfl
  have houterEval := eval_except_val m.sem.ops (m.liftS s) (m.liftS s) envUpd
    (.var (.inl mv)) (.localVar 0) valExpr hbase hkey hsvMapV.1 hlkK rfl
  have htval : t mv = Val.update (s mv) (m.keyV k) val := by
    rw [hupdFn mv, hupdExpr, houterEval]
    simp only [hsvMapV.1, hlkK, ↓reduceIte]
    rfl
  have hvalNe : val ≠ Val.atom (m.sem.ops.atomVal sent) := by
    have hform : evalForm m.sem.ops (m.liftS s) (m.liftS s) envRHS
        (.conj (shiftForm 2 br.preGuard) (shiftForm 1 br.postGuard)) := by
      change evalForm m.sem.ops (m.liftS s) (m.liftS s) envRHS (shiftForm 2 br.preGuard) ∧
        evalForm m.sem.ops (m.liftS s) (m.liftS s) envRHS (shiftForm 1 br.postGuard)
      refine ⟨?_, ?_⟩
      · have heq : envRHS = push (push envPre (m.keyV k)) oldVal := by
          simp only [envRHS, henvUpd]
        rw [heq, eval_shiftForm_push2]
        exact hpre
      · rw [eval_shiftForm_push1]
        exact hpost
    have := exprNeqAtom_sound_ext m.sem (m.liftS s) (m.liftS s) envRHS sent
      (.conj (shiftForm 2 br.preGuard) (shiftForm 1 br.postGuard)) hform hGuardNeq
    simpa [val, evalExpr] using this
  have hExtractVal : applyPathVal m.sem.ops val valPath = vVal := by
    have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envRHS
      valPath valExpr (shiftExpr 2 vExpr) hExtract
    have hshift : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envRHS
        (shiftExpr 2 vExpr) = vVal := by
      rw [hvdef]
      have h := eval_shiftExpr_push2 m.sem.ops (m.liftS s) (m.liftS s) envPre
        (m.keyV k) oldVal vExpr
      have heR : envRHS = push (push envPre (m.keyV k)) oldVal := by
        simp only [envRHS, henvUpd]
      rw [heR]
      exact h
    rw [hshift] at he
    simpa [val, evalExpr] using he
  have hmemKtbl : ∀ k' : Fin (sizes m.sp.gAlloc),
      Val.mem (m.keyV k') (Val.domain (s m.sp.tblVar)) := by
    intro k'
    rw [htotalTbl.2]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k')).mpr
      ⟨⟨m.sp.gAlloc, k'⟩, by simp [singleMask], rfl⟩
  intro k'
  dsimp only
  intro hne
  by_cases hkk : k' = k
  · subst hkk
    have happlyMap : m.mapEntryFlat t mv k' = val := by
      unfold Model.mapEntryFlat
      rw [htval]
      simpa [Model.keyV] using Val.apply_update_eq hsvMapV (hmemK) val
    have hnewTbl : m.tblEntry t k' = vVal := by
      unfold Model.tblEntry
      rw [htbl]
      simpa [Model.keyV] using Val.apply_update_eq htotalTbl.1 (hmemKtbl k') vVal
    rw [happlyMap, hnewTbl]
    exact hExtractVal.symm
  · have hkeyNe : m.keyV k' ≠ m.keyV k := fun heq => hkk (keyV_inj heq)
    have hmapOld : m.mapEntryFlat t mv k' = m.mapEntryFlat s mv k' := by
      unfold Model.mapEntryFlat
      rw [htval]
      rw [Val.apply_update_ne hsvMapV (by simpa [Model.keyV] using hkeyNe) val]
    have hne_s : m.mapEntryFlat s mv k' ≠ Val.atom (m.sem.ops.atomVal sent) := by
      rwa [hmapOld] at hne
    have hnewTbl : m.tblEntry t k' = m.tblEntry s k' := by
      unfold Model.tblEntry
      rw [htbl]
      simp only [Model.keyV]
      exact Val.apply_update_ne htotalTbl.1 hkeyNe vVal
    rw [hmapOld, hnewTbl]
    exact hsound k' hne_s


/-! ### Section 8 proofs: witness map soundness (broadcast1) -/

theorem mapWitnessSound_broadcast1 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (mv : V) (gO : Fin d) (msk : GroupMask d) (valPath : List Nat) (sent : Nat)
    (valExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hupdShape : br.updates mv =
      .fnConstruct (.groupSet msk)
        (.except (.fnApp (.var (.inl mv)) (.localVar 0)) (.localVar 1) valExpr))
    (hmask : maskEqb msk (singleMask gO) = true)
    (hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = some gO ∧
      m.mdTotal s md)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s)
    (hExtract : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      valExpr valPath (shiftExpr 3 vExpr) = true)
    (hsound : m.witnessMapSound s mv (some gO) valPath sent) :
    m.witnessMapSound t mv (some gO) valPath sent := by
  obtain ⟨md, hmdmem, hvar, houterMd, hmdTotal⟩ := hTotal
  have hmaskEq : msk = singleMask gO := maskEqb_sound hmask
  have htotOld := hmdTotal
  unfold Model.mdTotal at htotOld
  rw [houterMd] at htotOld
  have hsvOuter : Val.isSingleValuedFn (s md.var) := htotOld.1
  have hdomOuter : Val.domain (s md.var) = Val.groupSet (singleMask gO) := htotOld.2.1
  have hinner : ∀ o : Fin (sizes gO),
      Val.isSingleValuedFn (Val.apply (s md.var) (Val.key ⟨gO, o⟩)) ∧
      Val.domain (Val.apply (s md.var) (Val.key ⟨gO, o⟩)) =
        Val.groupSet (singleMask m.sp.gAlloc) := htotOld.2.2
  have hmemOuter : ∀ o : Fin (sizes gO),
      Val.mem (Val.key ⟨gO, o⟩) (Val.domain (s md.var)) := by
    intro o
    rw [hdomOuter]
    exact (Val.mem_groupSet_iff (singleMask gO) (Val.key ⟨gO, o⟩)).mpr
      ⟨⟨gO, o⟩, by simp [singleMask], rfl⟩
  have hmemK : ∀ o : Fin (sizes gO),
      Val.mem (m.keyV k) (Val.domain (Val.apply (s md.var) (Val.key ⟨gO, o⟩))) := by
    intro o
    rw [(hinner o).2]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
      ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩
  have hmemOuterV : ∀ o : Fin (sizes gO),
      Val.mem (Val.key ⟨gO, o⟩) (Val.domain (s mv)) := by
    intro o
    have := hmemOuter o
    simpa [hvar] using this
  have hbody : ∀ o : Fin (sizes gO),
      evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.key ⟨gO, o⟩))
        (.except (.fnApp (.var (.inl mv)) (.localVar 0)) (.localVar 1) valExpr) =
        Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
          (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push (push envUpd (Val.key ⟨gO, o⟩))
              (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr) := by
    intro o
    have hbase : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.key ⟨gO, o⟩))
        (.fnApp (.var (.inl mv)) (.localVar 0)) =
        Val.apply (s mv) (Val.key ⟨gO, o⟩) := by
      rfl
    have hkey : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.key ⟨gO, o⟩)) (.localVar 1) = m.keyV k := by
      simp only [evalExprRec, push]
      rw [henvUpd]
      rfl
    have hsvInner : Val.isSingleValuedFn (Val.apply (s md.var) (Val.key ⟨gO, o⟩)) :=
      (hinner o).1
    have hsvInnerV : Val.isSingleValuedFn (Val.apply (s mv) (Val.key ⟨gO, o⟩)) := by
      simpa [hvar] using hsvInner
    have hdomInnerV : Val.domain (Val.apply (s mv) (Val.key ⟨gO, o⟩)) =
        Val.groupSet (singleMask m.sp.gAlloc) := by
      simpa [hvar] using (hinner o).2
    have hmemKV : Val.mem (m.keyV k)
        (Val.domain (Val.apply (s mv) (Val.key ⟨gO, o⟩))) := by
      simpa [hvar, hdomInnerV] using hmemK o
    have hmapsK : Val.mapsTo (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
        (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) :=
      Val.mapsTo_of_mem_domain hsvInnerV hmemKV
    have hlkK := Val.fnLookup_unique hmapsK (fun w hw => hsvInnerV.2 _ _ _ hw hmapsK)
    have hex := eval_except_val m.sem.ops (m.liftS s) (m.liftS s)
      (push envUpd (Val.key ⟨gO, o⟩))
      (.fnApp (.var (.inl mv)) (.localVar 0)) (.localVar 1) valExpr
      hbase hkey hsvInnerV.1 hlkK rfl
    simp only [hsvInnerV.1, hlkK, ↓reduceIte] at hex
    simpa [evalExpr] using hex
  have htval : t mv = Val.fnConstruct (Val.groupSet (singleMask gO))
      (fun w => evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd w)
        (.except (.fnApp (.var (.inl mv)) (.localVar 0)) (.localVar 1) valExpr)) := by
    rw [hupdFn mv, hupdShape, hmaskEq, evalExpr_fnConstruct_step, evalExpr_groupSet']
  have happlyOuter : ∀ o : Fin (sizes gO),
      Val.apply (t mv) (Val.key ⟨gO, o⟩) =
        Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
          (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push (push envUpd (Val.key ⟨gO, o⟩))
              (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr) := by
    intro o
    rw [htval, val_fnConstruct_groupSet_apply_gen gO _ o]
    exact hbody o
  have hmemKtbl : ∀ k' : Fin (sizes m.sp.gAlloc),
      Val.mem (m.keyV k') (Val.domain (s m.sp.tblVar)) := by
    intro k'
    rw [htotalTbl.2]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k')).mpr
      ⟨⟨m.sp.gAlloc, k'⟩, by simp [singleMask], rfl⟩
  intro o k'
  dsimp only
  intro hne
  unfold Model.mapEntryOuter at hne ⊢
  rw [happlyOuter o] at hne ⊢
  have hsvInner : Val.isSingleValuedFn (Val.apply (s mv) (Val.key ⟨gO, o⟩)) := by
    simpa [hvar] using (hinner o).1
  have hdomInnerV : Val.domain (Val.apply (s mv) (Val.key ⟨gO, o⟩)) =
      Val.groupSet (singleMask m.sp.gAlloc) := by
    simpa [hvar] using (hinner o).2
  have hmapsK : Val.mapsTo (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
      (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) :=
    Val.mapsTo_of_mem_domain hsvInner (by simpa [hvar, hdomInnerV] using hmemK o)
  have hlkK := Val.fnLookup_unique hmapsK (fun w hw => hsvInner.2 _ _ _ hw hmapsK)
  by_cases hkk : k' = k
  · subst k'
    have hvalApply : Val.apply
        (Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
          (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push (push envUpd (Val.key ⟨gO, o⟩))
              (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr))
        (Val.key ⟨m.sp.gAlloc, k⟩) =
        evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          (push (push envUpd (Val.key ⟨gO, o⟩))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr := by
      exact Val.apply_update_eq hsvInner (by simpa [hvar, hdomInnerV] using hmemK o) _
    have hnewTbl : m.tblEntry t k = vVal := by
      unfold Model.tblEntry
      rw [htbl]
      simpa [Model.keyV] using Val.apply_update_eq htotalTbl.1 (hmemKtbl k) vVal
    have hextract := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s)
      (push (push envUpd (Val.key ⟨gO, o⟩))
        (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)))
      valPath valExpr (shiftExpr 3 vExpr) hExtract
    have hshift : evalExpr m.sem.ops (m.liftS s) (m.liftS s)
        (push (push envUpd (Val.key ⟨gO, o⟩))
          (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)))
        (shiftExpr 3 vExpr) = vVal := by
      rw [hvdef]
      have h := eval_shiftExpr_push3 m.sem.ops (m.liftS s) (m.liftS s) envPre
        (m.keyV k) (Val.key ⟨gO, o⟩)
        (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) vExpr
      have heq : push (push envUpd (Val.key ⟨gO, o⟩))
          (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) =
          push (push (push envPre (m.keyV k)) (Val.key ⟨gO, o⟩))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) := by
        simp only [henvUpd]
      rw [heq]
      exact h
    rw [hshift] at hextract
    rw [hvalApply, hnewTbl]
    simpa [evalExpr] using hextract.symm
  · have hkeyNe : m.keyV k' ≠ m.keyV k := fun heq => hkk (keyV_inj heq)
    have hkeyNe' : (Val.key (A := A) ⟨m.sp.gAlloc, k'⟩) ≠
        (Val.key (A := A) ⟨m.sp.gAlloc, k⟩) := by
      simpa [Model.keyV] using hkeyNe
    have hnewEntry : Val.apply
        (Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
          (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push (push envUpd (Val.key ⟨gO, o⟩))
              (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr))
        (Val.key ⟨m.sp.gAlloc, k'⟩) =
        Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (Val.key ⟨m.sp.gAlloc, k'⟩) := by
      exact Val.apply_update_ne hsvInner hkeyNe' _
    have hne_s : Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩))
        (Val.key ⟨m.sp.gAlloc, k'⟩) ≠ Val.atom (m.sem.ops.atomVal sent) := by
      simpa [hnewEntry] using hne
    have hnewTbl : m.tblEntry t k' = m.tblEntry s k' := by
      unfold Model.tblEntry
      rw [htbl]
      simp only [Model.keyV]
      exact Val.apply_update_ne htotalTbl.1 hkeyNe vVal
    rw [hnewEntry, hnewTbl]
    have hsoundO := hsound o k' hne_s
    unfold Model.mapEntryOuter at hsoundO
    exact hsoundO


/-! ### Section 8 proofs: witness map soundness (single1) -/

theorem mapWitnessSound_single1 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (mv : V) (gO : Fin d) (idxDb : Nat) (o : Fin (sizes gO))
    (valPath : List Nat) (sent : Nat)
    (valExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.localVar idxDb) = Val.key ⟨gO, o⟩)
    (hupdShape : br.updates mv =
      .except (.var (.inl mv)) (.localVar idxDb)
        (.except (.localVar 0) (.localVar 1) valExpr))
    (hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = some gO ∧
      md.defaultAtom = sent ∧ m.mdTotal s md)
    (hmapHold : m.mapDefaultsHold s)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htblT : t m.sp.tblVar = s m.sp.tblVar ∨
      ∃ (k0 : Fin (sizes m.sp.gAlloc)) (v0 : Val sizes A),
        t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k0) v0 ∧ v0 ≠ m.emptyV ∧
        (m.tblEntry s k0 = v0 ∨
          (m.tblEntry s k0 = m.emptyV ∧
            ∀ k' : Fin (sizes m.sp.gAlloc), m.tblEntry s k' ≠ v0)))
    (htotalTbl : m.tblTotal s)
    (hExtract : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      valExpr valPath (shiftExpr 3 vExpr) = true)
    (hsound : m.witnessMapSound s mv (some gO) valPath sent) :
    m.witnessMapSound t mv (some gO) valPath sent := by
  obtain ⟨md, hmdmem, hvar, houterMd, hdef, hmdTotal⟩ := hTotal
  have htotOld := hmdTotal
  unfold Model.mdTotal at htotOld
  rw [houterMd] at htotOld
  have hsvOuter : Val.isSingleValuedFn (s md.var) := htotOld.1
  have hdomOuter : Val.domain (s md.var) = Val.groupSet (singleMask gO) := htotOld.2.1
  have hinner : ∀ o' : Fin (sizes gO),
      Val.isSingleValuedFn (Val.apply (s md.var) (Val.key ⟨gO, o'⟩)) ∧
      Val.domain (Val.apply (s md.var) (Val.key ⟨gO, o'⟩)) =
        Val.groupSet (singleMask m.sp.gAlloc) := htotOld.2.2
  have hmemOuterO : Val.mem (Val.key ⟨gO, o⟩) (Val.domain (s mv)) := by
    have hmem : Val.mem (Val.key ⟨gO, o⟩) (Val.domain (s md.var)) := by
      rw [hdomOuter]
      exact (Val.mem_groupSet_iff (singleMask gO) (Val.key ⟨gO, o⟩)).mpr
        ⟨⟨gO, o⟩, by simp [singleMask], rfl⟩
    simpa [hvar] using hmem
  have hsvOuterV : Val.isSingleValuedFn (s mv) := by simpa [hvar] using hsvOuter
  have hmapsO : Val.mapsTo (s mv) (Val.key ⟨gO, o⟩)
      (Val.apply (s mv) (Val.key ⟨gO, o⟩)) :=
    Val.mapsTo_of_mem_domain hsvOuterV hmemOuterO
  have hlkO := Val.fnLookup_unique hmapsO (fun w hw => hsvOuterV.2 _ _ _ hw hmapsO)
  have hinnerO : Val.isSingleValuedFn (Val.apply (s mv) (Val.key ⟨gO, o⟩)) := by
    simpa [hvar] using (hinner o).1
  have hdomInnerO : Val.domain (Val.apply (s mv) (Val.key ⟨gO, o⟩)) =
      Val.groupSet (singleMask m.sp.gAlloc) := by
    simpa [hvar] using (hinner o).2
  have hmemK0 : Val.mem (m.keyV k) (Val.domain (Val.apply (s mv) (Val.key ⟨gO, o⟩))) := by
    rw [hdomInnerO]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
      ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩
  have hinnerEval : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
      (.except (.localVar 0) (.localVar 1) valExpr) =
      Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
        (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr) := by
    have hbase : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩))) (.localVar 0) =
        Val.apply (s mv) (Val.key ⟨gO, o⟩) := rfl
    have hkey : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩))) (.localVar 1) = m.keyV k := by
      simp only [evalExprRec, push]
      rw [henvUpd]
      rfl
    have hmapsK : Val.mapsTo (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
        (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) :=
      Val.mapsTo_of_mem_domain hinnerO hmemK0
    have hlkK := Val.fnLookup_unique hmapsK (fun w hw => hinnerO.2 _ _ _ hw hmapsK)
    have hex := eval_except_val m.sem.ops (m.liftS s) (m.liftS s)
      (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
      (.localVar 0) (.localVar 1) valExpr hbase hkey hinnerO.1 hlkK rfl
    simp only [hinnerO.1, hlkK, ↓reduceIte] at hex
    simpa [evalExpr] using hex
  have houterEval := eval_except_val m.sem.ops (m.liftS s) (m.liftS s) envUpd
    (.var (.inl mv)) (.localVar idxDb)
    (.except (.localVar 0) (.localVar 1) valExpr)
    (bv := s mv) (kv := Val.key (A := A) ⟨gO, o⟩)
    (old := Val.apply (s mv) (Val.key ⟨gO, o⟩))
    (val := Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
      (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
          (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr))
    (by rfl) hkeyO hsvOuterV.1 hlkO (by
      change evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
        (.except (.localVar 0) (.localVar 1) valExpr) = _
      exact hinnerEval)
  let innerNew := Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
    (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
        (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr)
  have htval : t mv = Val.update (s mv) (Val.key ⟨gO, o⟩) innerNew := by
    rw [hupdFn mv, hupdShape, houterEval]
    simp only [hsvOuterV.1, hlkO, ↓reduceIte]
    rfl
  have hmemKtbl : ∀ k' : Fin (sizes m.sp.gAlloc),
      Val.mem (m.keyV k') (Val.domain (s m.sp.tblVar)) := by
    intro k'
    rw [htotalTbl.2]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k')).mpr
      ⟨⟨m.sp.gAlloc, k'⟩, by simp [singleMask], rfl⟩
  have hkeyNeO : ∀ o' : Fin (sizes gO), o' ≠ o →
      Val.key (A := A) ⟨gO, o'⟩ ≠ Val.key (A := A) ⟨gO, o⟩ := by
    intro o' hoo heq
    have hk := Val.key_inj heq
    cases hk
    exact hoo rfl
  intro o' k'
  dsimp only
  intro hne
  unfold Model.mapEntryOuter at hne ⊢
  by_cases hoo : o' = o
  · subst o'
    rw [htval]
    rw [htval] at hne
    have hout : Val.apply (Val.update (s mv) (Val.key ⟨gO, o⟩) innerNew)
        (Val.key ⟨gO, o⟩) = innerNew :=
      Val.apply_update_eq hsvOuterV hmemOuterO innerNew
    rw [hout] at hne ⊢
    by_cases hkk : k' = k
    · subst k'
      have hnewEntry : Val.apply innerNew (Val.key ⟨m.sp.gAlloc, k⟩) =
          evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
              (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr := by
        unfold innerNew
        simpa [Model.keyV] using Val.apply_update_eq hinnerO hmemK0
          (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
              (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr)
      have hnewTbl : m.tblEntry t k = vVal := by
        unfold Model.tblEntry
        rw [htbl]
        simpa [Model.keyV] using Val.apply_update_eq htotalTbl.1 (hmemKtbl k) vVal
      have hextract := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s)
        (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
          (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)))
        valPath valExpr (shiftExpr 3 vExpr) hExtract
      have hshift : evalExpr m.sem.ops (m.liftS s) (m.liftS s)
          (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)))
          (shiftExpr 3 vExpr) = vVal := by
        rw [hvdef]
        have h := eval_shiftExpr_push3 m.sem.ops (m.liftS s) (m.liftS s) envPre
          (m.keyV k) (Val.apply (s mv) (Val.key ⟨gO, o⟩))
          (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) vExpr
        have heq : push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) =
            push (push (push envPre (m.keyV k)) (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
              (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) := by
          simp only [henvUpd]
        rw [heq]
        exact h
      rw [hshift] at hextract
      rw [hnewEntry, hnewTbl]
      simpa [evalExpr] using hextract.symm
    · have hkeyNe : m.keyV k' ≠ m.keyV k := fun heq => hkk (keyV_inj heq)
      have hkeyNe' : Val.key (A := A) ⟨m.sp.gAlloc, k'⟩ ≠
          Val.key (A := A) ⟨m.sp.gAlloc, k⟩ := by
        simpa [Model.keyV] using hkeyNe
      have hnewEntry : Val.apply innerNew (Val.key ⟨m.sp.gAlloc, k'⟩) =
          Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (Val.key ⟨m.sp.gAlloc, k'⟩) := by
        unfold innerNew
        exact Val.apply_update_ne hinnerO hkeyNe' _
      have hnewTbl : m.tblEntry t k' = m.tblEntry s k' := by
        unfold Model.tblEntry
        rw [htbl]
        simp only [Model.keyV]
        exact Val.apply_update_ne htotalTbl.1 hkeyNe vVal
      have hne_s : Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩))
          (Val.key ⟨m.sp.gAlloc, k'⟩) ≠ Val.atom (m.sem.ops.atomVal sent) := by
        simpa [hnewEntry] using hne
      rw [hnewEntry, hnewTbl]
      have hsoundO := hsound o k' hne_s
      unfold Model.mapEntryOuter at hsoundO
      exact hsoundO
  · rw [htval]
    have houtEq : Val.apply (Val.update (s mv) (Val.key ⟨gO, o⟩) innerNew)
        (Val.key ⟨gO, o'⟩) = Val.apply (s mv) (Val.key ⟨gO, o'⟩) :=
      Val.apply_update_ne hsvOuterV (hkeyNeO o' hoo) innerNew
    rw [houtEq]
    have hne_old : Val.apply (Val.apply (s mv) (Val.key ⟨gO, o'⟩))
        (Val.key ⟨m.sp.gAlloc, k'⟩) ≠ Val.atom (m.sem.ops.atomVal sent) := by
      have hh : Val.apply (t mv) (Val.key ⟨gO, o'⟩) =
          Val.apply (s mv) (Val.key ⟨gO, o'⟩) := by
        rw [htval]
        exact houtEq
      simpa [hh] using hne
    rcases htblT with heq | ⟨k0, v0, hup0, hvne0, hcases0⟩
    · have htEq : m.tblEntry t k' = m.tblEntry s k' := by
        unfold Model.tblEntry
        rw [heq]
      rw [htEq]
      have hold := hsound o' k' hne_old
      unfold Model.mapEntryOuter at hold
      exact hold
    · by_cases hk0k : k0 = k'
      · subst k0
        rcases hcases0 with hhit | ⟨hfree, hmiss⟩
        · have hnewTbl : m.tblEntry t k' = v0 := by
            unfold Model.tblEntry
            rw [hup0]
            simpa [Model.keyV] using Val.apply_update_eq htotalTbl.1 (hmemKtbl k') v0
          rw [hnewTbl]
          have hold := hsound o' k' hne_old
          unfold Model.mapEntryOuter at hold
          rw [← hhit]
          exact hold
        · exfalso
          have hsent := mapEntryOuter_fresh_sentinel m s md mv sent gO hmdmem hvar
            houterMd hdef hmapHold hfree o'
          exact hne_old hsent
      · have htEq : m.tblEntry t k' = m.tblEntry s k' := by
          unfold Model.tblEntry
          rw [hup0]
          simp only [Model.keyV]
          exact Val.apply_update_ne htotalTbl.1 (by
            intro heq
            apply hk0k
            exact (keyV_inj (by simpa [Model.keyV] using heq)).symm) v0
        rw [htEq]
        have hold := hsound o' k' hne_old
        unfold Model.mapEntryOuter at hold
        exact hold


/-! ### Section 8 proofs: witness map has-preservation (single0) -/

theorem witnessMapHas_single0 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (mv : V) (valPath : List Nat) (sent : Nat)
    (valExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hpre : evalForm m.sem.ops (m.liftS s) (m.liftS s) envPre br.preGuard)
    (hpost : evalForm m.sem.ops (m.liftS s) (m.liftS s) envUpd br.postGuard)
    (hupdShape : br.updates mv =
      .except (.var (.inl mv)) (.localVar 0) valExpr)
    (hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = none ∧
      md.defaultAtom = sent ∧ m.mdTotal s md)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s)
    (hExtract : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      valExpr valPath (shiftExpr 2 vExpr) = true)
    (hGuardNeq : @exprNeqAtom d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      sent (.conj (shiftForm 2 br.preGuard) (shiftForm 1 br.postGuard)) valExpr = true)
    (hsound : m.witnessMapSound s mv none valPath sent)
    {k0 : Fin (sizes m.sp.gAlloc)}
    (hhas : m.witnessMapHas s mv none valPath sent k0) :
    m.witnessMapHas t mv none valPath sent k0 := by
  obtain ⟨md, hmdmem, hvar, houterMd, hdef, hmdTotal⟩ := hTotal
  have htotOld := hmdTotal
  unfold Model.mdTotal at htotOld
  rw [houterMd] at htotOld
  have hsvMap : Val.isSingleValuedFn (s md.var) := htotOld.1
  have hdomMap : Val.domain (s md.var) = Val.groupSet (singleMask m.sp.gAlloc) := htotOld.2
  have hsvMapV : Val.isSingleValuedFn (s mv) := by simpa [hvar] using hsvMap
  have hdomMapV : Val.domain (s mv) = Val.groupSet (singleMask m.sp.gAlloc) := by
    simpa [hvar] using hdomMap
  have hmemK : Val.mem (m.keyV k) (Val.domain (s mv)) := by
    rw [hdomMapV]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
      ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩
  have hmapsK : Val.mapsTo (s mv) (m.keyV k) (Val.apply (s mv) (m.keyV k)) :=
    Val.mapsTo_of_mem_domain hsvMapV hmemK
  have hlkK := Val.fnLookup_unique hmapsK (fun w hw => hsvMapV.2 _ _ _ hw hmapsK)
  let oldVal := Val.apply (s mv) (m.keyV k)
  let envRHS := push envUpd oldVal
  let val := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err) envRHS valExpr
  have hbase : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.var (.inl mv)) = s mv := by rfl
  have hkey : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.localVar 0) = m.keyV k := by
    rw [henvUpd]
    rfl
  have houterEval := eval_except_val m.sem.ops (m.liftS s) (m.liftS s) envUpd
    (.var (.inl mv)) (.localVar 0) valExpr hbase hkey hsvMapV.1 hlkK rfl
  have htval : t mv = Val.update (s mv) (m.keyV k) val := by
    rw [hupdFn mv, hupdShape, houterEval]
    simp only [hsvMapV.1, hlkK, ↓reduceIte]
    rfl
  have hvalNe : val ≠ Val.atom (m.sem.ops.atomVal sent) := by
    have hform : evalForm m.sem.ops (m.liftS s) (m.liftS s) envRHS
        (.conj (shiftForm 2 br.preGuard) (shiftForm 1 br.postGuard)) := by
      change evalForm m.sem.ops (m.liftS s) (m.liftS s) envRHS (shiftForm 2 br.preGuard) ∧
        evalForm m.sem.ops (m.liftS s) (m.liftS s) envRHS (shiftForm 1 br.postGuard)
      refine ⟨?_, ?_⟩
      · have heq : envRHS = push (push envPre (m.keyV k)) oldVal := by
          simp only [envRHS, henvUpd]
        rw [heq, eval_shiftForm_push2]
        exact hpre
      · rw [eval_shiftForm_push1]
        exact hpost
    have := exprNeqAtom_sound_ext m.sem (m.liftS s) (m.liftS s) envRHS sent
      (.conj (shiftForm 2 br.preGuard) (shiftForm 1 br.postGuard)) hform hGuardNeq
    simpa [val, evalExpr] using this
  have hTotal0 : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = none ∧
      m.mdTotal s md := ⟨md, hmdmem, hvar, houterMd, hmdTotal⟩
  have hsoundT : m.witnessMapSound t mv none valPath sent :=
    mapWitnessSound_single0 m s t br envPre envUpd vExpr k vVal mv valPath sent valExpr
      hupdFn henvUpd hvdef hpre hpost hupdShape hTotal0 htbl htotalTbl hExtract hGuardNeq hsound
  have hmapE : ∀ k' : Fin (sizes m.sp.gAlloc),
      m.mapEntryFlat t mv k' = if k' = k then val else m.mapEntryFlat s mv k' := by
    intro k'
    unfold Model.mapEntryFlat
    rw [htval]
    by_cases hkk : k' = k
    · subst k'
      have hup := Val.apply_update_eq hsvMapV hmemK val
      simpa [Model.keyV] using hup
    · rw [Val.apply_update_ne hsvMapV (by
        intro heq; apply hkk; exact keyV_inj (by simpa [Model.keyV] using heq)) val]
      simp [hkk]
  unfold Model.witnessMapHas
  dsimp only
  have hentryNe : m.mapEntryFlat t mv k0 ≠ Val.atom (m.sem.ops.atomVal sent) := by
    rw [hmapE k0]
    by_cases hkk : k0 = k
    · simp only [hkk, ↓reduceIte]
      exact hvalNe
    · simp only [hkk, ↓reduceIte]
      exact hhas.1
  refine ⟨hentryNe, ?_⟩
  have hEq := hsoundT k0 hentryNe
  exact hEq.symm


/-! ### Section 8 proofs: witness map has-preservation (broadcast1) -/

theorem witnessMapHas_broadcast1 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (mv : V) (gO : Fin d) (msk : GroupMask d) (valPath : List Nat) (sent : Nat)
    (valExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hpre : evalForm m.sem.ops (m.liftS s) (m.liftS s) envPre br.preGuard)
    (hpost : evalForm m.sem.ops (m.liftS s) (m.liftS s) envUpd br.postGuard)
    (hupdShape : br.updates mv =
      .fnConstruct (.groupSet msk)
        (.except (.fnApp (.var (.inl mv)) (.localVar 0)) (.localVar 1) valExpr))
    (hmask : maskEqb msk (singleMask gO) = true)
    (hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = some gO ∧
      md.defaultAtom = sent ∧ m.mdTotal s md)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s)
    (hExtract : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      valExpr valPath (shiftExpr 3 vExpr) = true)
    (hGuardNeq : @exprNeqAtom d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      sent (.conj (shiftForm 3 br.preGuard) (shiftForm 2 br.postGuard)) valExpr = true)
    (o0 : Fin (sizes gO))
    {k0 : Fin (sizes m.sp.gAlloc)}
    (hhas : m.witnessMapHas s mv (some gO) valPath sent k0) :
    m.witnessMapHas t mv (some gO) valPath sent k0 := by
  obtain ⟨md, hmdmem, hvar, houterMd, hdef, hmdTotal⟩ := hTotal
  have hmaskEq : msk = singleMask gO := maskEqb_sound hmask
  have htotOld := hmdTotal
  unfold Model.mdTotal at htotOld
  rw [houterMd] at htotOld
  have hsvOuter : Val.isSingleValuedFn (s md.var) := htotOld.1
  have hdomOuter : Val.domain (s md.var) = Val.groupSet (singleMask gO) := htotOld.2.1
  have hinner : ∀ o : Fin (sizes gO),
      Val.isSingleValuedFn (Val.apply (s md.var) (Val.key ⟨gO, o⟩)) ∧
      Val.domain (Val.apply (s md.var) (Val.key ⟨gO, o⟩)) =
        Val.groupSet (singleMask m.sp.gAlloc) := htotOld.2.2
  have hinnerV : ∀ o : Fin (sizes gO),
      Val.isSingleValuedFn (Val.apply (s mv) (Val.key ⟨gO, o⟩)) ∧
      Val.domain (Val.apply (s mv) (Val.key ⟨gO, o⟩)) =
        Val.groupSet (singleMask m.sp.gAlloc) := by
    intro o
    simpa [hvar] using hinner o
  have hmemK : ∀ o : Fin (sizes gO),
      Val.mem (m.keyV k) (Val.domain (Val.apply (s mv) (Val.key ⟨gO, o⟩))) := by
    intro o
    rw [(hinnerV o).2]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
      ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩
  have hbody : ∀ o : Fin (sizes gO),
      evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.key ⟨gO, o⟩))
        (.except (.fnApp (.var (.inl mv)) (.localVar 0)) (.localVar 1) valExpr) =
        Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
          (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push (push envUpd (Val.key ⟨gO, o⟩))
              (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr) := by
    intro o
    have hbase : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.key ⟨gO, o⟩))
        (.fnApp (.var (.inl mv)) (.localVar 0)) =
        Val.apply (s mv) (Val.key ⟨gO, o⟩) := rfl
    have hkey : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.key ⟨gO, o⟩)) (.localVar 1) = m.keyV k := by
      simp only [evalExprRec, push]
      rw [henvUpd]
      rfl
    have hsvInner := (hinnerV o).1
    have hmapsK : Val.mapsTo (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
        (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) :=
      Val.mapsTo_of_mem_domain hsvInner (hmemK o)
    have hlkK := Val.fnLookup_unique hmapsK (fun w hw => hsvInner.2 _ _ _ hw hmapsK)
    have hex := eval_except_val m.sem.ops (m.liftS s) (m.liftS s)
      (push envUpd (Val.key ⟨gO, o⟩))
      (.fnApp (.var (.inl mv)) (.localVar 0)) (.localVar 1) valExpr
      hbase hkey hsvInner.1 hlkK rfl
    simp only [hsvInner.1, hlkK, ↓reduceIte] at hex
    simpa [evalExpr] using hex
  have htval : t mv = Val.fnConstruct (Val.groupSet (singleMask gO))
      (fun w => evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd w)
        (.except (.fnApp (.var (.inl mv)) (.localVar 0)) (.localVar 1) valExpr)) := by
    rw [hupdFn mv, hupdShape, hmaskEq, evalExpr_fnConstruct_step, evalExpr_groupSet']
  have happlyOuter : ∀ o : Fin (sizes gO),
      Val.apply (t mv) (Val.key ⟨gO, o⟩) =
        Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
          (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push (push envUpd (Val.key ⟨gO, o⟩))
              (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr) := by
    intro o
    rw [htval, val_fnConstruct_groupSet_apply_gen gO _ o]
    exact hbody o
  have hmemKtbl : ∀ k' : Fin (sizes m.sp.gAlloc),
      Val.mem (m.keyV k') (Val.domain (s m.sp.tblVar)) := by
    intro k'
    rw [htotalTbl.2]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k')).mpr
      ⟨⟨m.sp.gAlloc, k'⟩, by simp [singleMask], rfl⟩
  by_cases hkk : k0 = k
  · subst k0
    refine ⟨o0, ?_, ?_⟩
    · unfold Model.mapEntryOuter
      rw [happlyOuter o0]
      have hsvInner := (hinnerV o0).1
      have hnewEntry : Val.apply
          (Val.update (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k)
            (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
              (push (push envUpd (Val.key ⟨gO, o0⟩))
                (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k))) valExpr))
          (Val.key ⟨m.sp.gAlloc, k⟩) =
          evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push (push envUpd (Val.key ⟨gO, o0⟩))
              (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k))) valExpr := by
        simpa [Model.keyV] using Val.apply_update_eq hsvInner (hmemK o0) _
      rw [hnewEntry]
      have henvDeep : push (push envUpd (Val.key ⟨gO, o0⟩))
          (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k)) =
          push (push envUpd (Val.key ⟨gO, o0⟩))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k)) := rfl
      have hform : evalForm m.sem.ops (m.liftS s) (m.liftS s)
          (push (push envUpd (Val.key ⟨gO, o0⟩))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k)))
          (.conj (shiftForm 3 br.preGuard) (shiftForm 2 br.postGuard)) := by
        change evalForm m.sem.ops (m.liftS s) (m.liftS s) _ (shiftForm 3 br.preGuard) ∧
          evalForm m.sem.ops (m.liftS s) (m.liftS s) _ (shiftForm 2 br.postGuard)
        refine ⟨?_, ?_⟩
        · rw [henvUpd, eval_shiftForm_push3]
          exact hpre
        · rw [eval_shiftForm_push2]
          exact hpost
      have hne := exprNeqAtom_sound_ext m.sem (m.liftS s) (m.liftS s)
        (push (push envUpd (Val.key ⟨gO, o0⟩))
          (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k)))
        sent (.conj (shiftForm 3 br.preGuard) (shiftForm 2 br.postGuard)) hform hGuardNeq
      simpa [evalExpr] using hne
    · unfold Model.mapEntryOuter
      rw [happlyOuter o0]
      have hsvInner := (hinnerV o0).1
      have hnewEntry : Val.apply
          (Val.update (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k)
            (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
              (push (push envUpd (Val.key ⟨gO, o0⟩))
                (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k))) valExpr))
          (Val.key ⟨m.sp.gAlloc, k⟩) =
          evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push (push envUpd (Val.key ⟨gO, o0⟩))
              (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k))) valExpr := by
        simpa [Model.keyV] using Val.apply_update_eq hsvInner (hmemK o0) _
      rw [hnewEntry]
      have hnewTbl : m.tblEntry t k = vVal := by
        unfold Model.tblEntry
        rw [htbl]
        simpa [Model.keyV] using Val.apply_update_eq htotalTbl.1 (hmemKtbl k) vVal
      rw [hnewTbl]
      have hextract := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s)
        (push (push envUpd (Val.key ⟨gO, o0⟩))
          (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k)))
        valPath valExpr (shiftExpr 3 vExpr) hExtract
      have hshift : evalExpr m.sem.ops (m.liftS s) (m.liftS s)
          (push (push envUpd (Val.key ⟨gO, o0⟩))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k)))
          (shiftExpr 3 vExpr) = vVal := by
        rw [hvdef]
        have h := eval_shiftExpr_push3 m.sem.ops (m.liftS s) (m.liftS s) envPre
          (m.keyV k) (Val.key ⟨gO, o0⟩)
          (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k)) vExpr
        have heq : push (push envUpd (Val.key ⟨gO, o0⟩))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k)) =
            push (push (push envPre (m.keyV k)) (Val.key ⟨gO, o0⟩))
              (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k)) := by
          simp only [henvUpd]
        rw [heq]
        exact h
      rw [hshift] at hextract
      simpa [evalExpr] using hextract
  · rcases hhas with ⟨o, hne, hval⟩
    refine ⟨o, ?_, ?_⟩
    · unfold Model.mapEntryOuter at hne ⊢
      rw [happlyOuter o]
      have hsvInner := (hinnerV o).1
      have hkeyNe : m.keyV k0 ≠ m.keyV k := fun heq => hkk (keyV_inj heq)
      have hnewEntry : Val.apply
          (Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
            (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
              (push (push envUpd (Val.key ⟨gO, o⟩))
                (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr))
          (Val.key ⟨m.sp.gAlloc, k0⟩) =
          Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (Val.key ⟨m.sp.gAlloc, k0⟩) := by
        exact Val.apply_update_ne hsvInner (by simpa [Model.keyV] using hkeyNe) _
      rw [hnewEntry]
      exact hne
    · unfold Model.mapEntryOuter at hval ⊢
      rw [happlyOuter o]
      have hsvInner := (hinnerV o).1
      have hkeyNe : m.keyV k0 ≠ m.keyV k := fun heq => hkk (keyV_inj heq)
      have hnewEntry : Val.apply
          (Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
            (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
              (push (push envUpd (Val.key ⟨gO, o⟩))
                (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr))
          (Val.key ⟨m.sp.gAlloc, k0⟩) =
          Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (Val.key ⟨m.sp.gAlloc, k0⟩) := by
        exact Val.apply_update_ne hsvInner (by simpa [Model.keyV] using hkeyNe) _
      have hnewTbl : m.tblEntry t k0 = m.tblEntry s k0 := by
        unfold Model.tblEntry
        rw [htbl]
        simp only [Model.keyV]
        exact Val.apply_update_ne htotalTbl.1 hkeyNe vVal
      rw [hnewEntry, hnewTbl]
      exact hval


/-! ### Section 8 proofs: witness map has-preservation (single1) -/

theorem witnessMapHas_single1 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (mv : V) (gO : Fin d) (idxDb : Nat) (o : Fin (sizes gO))
    (valPath : List Nat) (sent : Nat)
    (valExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.localVar idxDb) = Val.key ⟨gO, o⟩)
    (hpre : evalForm m.sem.ops (m.liftS s) (m.liftS s) envPre br.preGuard)
    (hpost : evalForm m.sem.ops (m.liftS s) (m.liftS s) envUpd br.postGuard)
    (hupdShape : br.updates mv =
      .except (.var (.inl mv)) (.localVar idxDb)
        (.except (.localVar 0) (.localVar 1) valExpr))
    (hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = some gO ∧
      md.defaultAtom = sent ∧ m.mdTotal s md)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s)
    (hExtract : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      valExpr valPath (shiftExpr 3 vExpr) = true)
    (hGuardNeq : @exprNeqAtom d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      sent (.conj (shiftForm 3 br.preGuard) (shiftForm 2 br.postGuard)) valExpr = true)
    {k0 : Fin (sizes m.sp.gAlloc)}
    (hhas : m.witnessMapHas s mv (some gO) valPath sent k0) :
    m.witnessMapHas t mv (some gO) valPath sent k0 := by
  obtain ⟨md, hmdmem, hvar, houterMd, hdef, hmdTotal⟩ := hTotal
  have htotOld := hmdTotal
  unfold Model.mdTotal at htotOld
  rw [houterMd] at htotOld
  have hsvOuter : Val.isSingleValuedFn (s md.var) := htotOld.1
  have hdomOuter : Val.domain (s md.var) = Val.groupSet (singleMask gO) := htotOld.2.1
  have hinner : ∀ o' : Fin (sizes gO),
      Val.isSingleValuedFn (Val.apply (s md.var) (Val.key ⟨gO, o'⟩)) ∧
      Val.domain (Val.apply (s md.var) (Val.key ⟨gO, o'⟩)) =
        Val.groupSet (singleMask m.sp.gAlloc) := htotOld.2.2
  have hinnerV : ∀ o' : Fin (sizes gO),
      Val.isSingleValuedFn (Val.apply (s mv) (Val.key ⟨gO, o'⟩)) ∧
      Val.domain (Val.apply (s mv) (Val.key ⟨gO, o'⟩)) =
        Val.groupSet (singleMask m.sp.gAlloc) := by
    intro o'
    simpa [hvar] using hinner o'
  have hsvOuterV : Val.isSingleValuedFn (s mv) := by simpa [hvar] using hsvOuter
  have hmemOuterO : Val.mem (Val.key ⟨gO, o⟩) (Val.domain (s mv)) := by
    have hmem : Val.mem (Val.key ⟨gO, o⟩) (Val.domain (s md.var)) := by
      rw [hdomOuter]
      exact (Val.mem_groupSet_iff (singleMask gO) (Val.key ⟨gO, o⟩)).mpr
        ⟨⟨gO, o⟩, by simp [singleMask], rfl⟩
    simpa [hvar] using hmem
  have hmapsO : Val.mapsTo (s mv) (Val.key ⟨gO, o⟩)
      (Val.apply (s mv) (Val.key ⟨gO, o⟩)) :=
    Val.mapsTo_of_mem_domain hsvOuterV hmemOuterO
  have hlkO := Val.fnLookup_unique hmapsO (fun w hw => hsvOuterV.2 _ _ _ hw hmapsO)
  have hmapsK0 : Val.mapsTo (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
      (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) :=
    Val.mapsTo_of_mem_domain (hinnerV o).1 (by
      rw [(hinnerV o).2]
      exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
        ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩)
  have hlkK := Val.fnLookup_unique hmapsK0 (fun w hw => (hinnerV o).1.2 _ _ _ hw hmapsK0)
  have hinnerEval : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
      (.except (.localVar 0) (.localVar 1) valExpr) =
      Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
        (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr) := by
    have hbase : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩))) (.localVar 0) =
        Val.apply (s mv) (Val.key ⟨gO, o⟩) := rfl
    have hkey : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩))) (.localVar 1) = m.keyV k := by
      simp only [evalExprRec, push]
      rw [henvUpd]
      rfl
    have hex := eval_except_val m.sem.ops (m.liftS s) (m.liftS s)
      (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
      (.localVar 0) (.localVar 1) valExpr hbase hkey (hinnerV o).1.1 hlkK rfl
    simp only [(hinnerV o).1.1, hlkK, ↓reduceIte] at hex
    simpa [evalExpr] using hex
  let innerNew := Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
    (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
        (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr)
  have houterEval := eval_except_val m.sem.ops (m.liftS s) (m.liftS s) envUpd
    (.var (.inl mv)) (.localVar idxDb)
    (.except (.localVar 0) (.localVar 1) valExpr)
    (bv := s mv) (kv := Val.key (A := A) ⟨gO, o⟩)
    (old := Val.apply (s mv) (Val.key ⟨gO, o⟩))
    (val := innerNew)
    (by rfl) hkeyO hsvOuterV.1 hlkO (by
      change evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
        (.except (.localVar 0) (.localVar 1) valExpr) = innerNew
      exact hinnerEval)
  have htval : t mv = Val.update (s mv) (Val.key ⟨gO, o⟩) innerNew := by
    rw [hupdFn mv, hupdShape, houterEval]
    simp only [hsvOuterV.1, hlkO, ↓reduceIte]
  have hmemKtbl : ∀ k' : Fin (sizes m.sp.gAlloc),
      Val.mem (m.keyV k') (Val.domain (s m.sp.tblVar)) := by
    intro k'
    rw [htotalTbl.2]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k')).mpr
      ⟨⟨m.sp.gAlloc, k'⟩, by simp [singleMask], rfl⟩
  have hkeyNeO : ∀ o' : Fin (sizes gO), o' ≠ o →
      Val.key (A := A) ⟨gO, o'⟩ ≠ Val.key (A := A) ⟨gO, o⟩ := by
    intro o' hoo heq
    have hk := Val.key_inj heq
    cases hk
    exact hoo rfl
  by_cases hkk : k0 = k
  · subst k0
    have hout : Val.apply (Val.update (s mv) (Val.key ⟨gO, o⟩) innerNew)
        (Val.key ⟨gO, o⟩) = innerNew :=
      Val.apply_update_eq hsvOuterV hmemOuterO innerNew
    have hnewEntry : Val.apply innerNew (Val.key ⟨m.sp.gAlloc, k⟩) =
        evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr := by
      unfold innerNew
      simpa [Model.keyV] using Val.apply_update_eq (hinnerV o).1 (by
        rw [(hinnerV o).2]
        exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
          ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩)
        (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr)
    refine ⟨o, ?_, ?_⟩
    · unfold Model.mapEntryOuter
      rw [htval, hout, hnewEntry]
      have hform : evalForm m.sem.ops (m.liftS s) (m.liftS s)
          (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)))
          (.conj (shiftForm 3 br.preGuard) (shiftForm 2 br.postGuard)) := by
        change evalForm m.sem.ops (m.liftS s) (m.liftS s) _ (shiftForm 3 br.preGuard) ∧
          evalForm m.sem.ops (m.liftS s) (m.liftS s) _ (shiftForm 2 br.postGuard)
        refine ⟨?_, ?_⟩
        · rw [henvUpd, eval_shiftForm_push3]
          exact hpre
        · rw [eval_shiftForm_push2]
          exact hpost
      have hne := exprNeqAtom_sound_ext m.sem (m.liftS s) (m.liftS s)
        (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
          (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)))
        sent (.conj (shiftForm 3 br.preGuard) (shiftForm 2 br.postGuard)) hform hGuardNeq
      simpa [evalExpr] using hne
    · unfold Model.mapEntryOuter
      rw [htval, hout, hnewEntry]
      have hnewTbl : m.tblEntry t k = vVal := by
        unfold Model.tblEntry
        rw [htbl]
        simpa [Model.keyV] using Val.apply_update_eq htotalTbl.1 (hmemKtbl k) vVal
      rw [hnewTbl]
      have hextract := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s)
        (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
          (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)))
        valPath valExpr (shiftExpr 3 vExpr) hExtract
      have hshift : evalExpr m.sem.ops (m.liftS s) (m.liftS s)
          (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)))
          (shiftExpr 3 vExpr) = vVal := by
        rw [hvdef]
        have h := eval_shiftExpr_push3 m.sem.ops (m.liftS s) (m.liftS s) envPre
          (m.keyV k) (Val.apply (s mv) (Val.key ⟨gO, o⟩))
          (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) vExpr
        have heq : push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) =
            push (push (push envPre (m.keyV k)) (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
              (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) := by
          simp only [henvUpd]
        rw [heq]
        exact h
      rw [hshift] at hextract
      simpa [evalExpr] using hextract
  · rcases hhas with ⟨o', hne, hval⟩
    have hkeyNe : m.keyV k0 ≠ m.keyV k := fun heq => hkk (keyV_inj heq)
    have houterNew : Val.apply (t mv) (Val.key ⟨gO, o'⟩) =
        if o' = o then innerNew else Val.apply (s mv) (Val.key ⟨gO, o'⟩) := by
      rw [htval]
      by_cases hoo : o' = o
      · subst o'
        rw [Val.apply_update_eq hsvOuterV hmemOuterO]
        simp
      · rw [Val.apply_update_ne hsvOuterV (hkeyNeO o' hoo)]
        simp [hoo]
    have hinnerNew : Val.apply innerNew (Val.key ⟨m.sp.gAlloc, k0⟩) =
        Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (Val.key ⟨m.sp.gAlloc, k0⟩) := by
      unfold innerNew
      exact Val.apply_update_ne (hinnerV o).1 (by simpa [Model.keyV] using hkeyNe) _
    have hnewEntry : Val.apply (Val.apply (t mv) (Val.key ⟨gO, o'⟩))
        (Val.key ⟨m.sp.gAlloc, k0⟩) =
        Val.apply (Val.apply (s mv) (Val.key ⟨gO, o'⟩)) (Val.key ⟨m.sp.gAlloc, k0⟩) := by
      rw [houterNew]
      by_cases hoo : o' = o
      · simp only [hoo, ↓reduceIte]
        rw [hinnerNew]
      · simp only [hoo, ↓reduceIte]
    have hnewTbl : m.tblEntry t k0 = m.tblEntry s k0 := by
      unfold Model.tblEntry
      rw [htbl]
      simp only [Model.keyV]
      exact Val.apply_update_ne htotalTbl.1 hkeyNe vVal
    refine ⟨o', ?_, ?_⟩
    · unfold Model.mapEntryOuter at hne ⊢
      rw [hnewEntry]
      exact hne
    · unfold Model.mapEntryOuter at hval ⊢
      rw [hnewEntry, hnewTbl]
      exact hval


/-! ### Section 8 proofs: set witness soundness (add0) -/

theorem eval_shiftExpr_push1 {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A)
    (a : Val sizes A) (e : Expr d V) :
    evalExpr ops s t (push env a) (shiftExpr 1 e) = evalExpr ops s t env e := by
  unfold shiftExpr evalExpr
  apply shiftExprAux_eval ops s t (fun _ => Val.err) 1 0 env (push env a)
  intro i
  simp only [Nat.not_lt_zero, ↓reduceIte]
  simp [push]

theorem tblEntry_update_spec {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s) :
    m.tblEntry t k = vVal ∧
      ∀ k' : Fin (sizes m.sp.gAlloc), k' ≠ k → m.tblEntry t k' = m.tblEntry s k' := by
  have hmemKtbl : ∀ k' : Fin (sizes m.sp.gAlloc),
      Val.mem (m.keyV k') (Val.domain (s m.sp.tblVar)) := by
    intro k'
    rw [htotalTbl.2]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k')).mpr
      ⟨⟨m.sp.gAlloc, k'⟩, by simp [singleMask], rfl⟩
  refine ⟨?_, ?_⟩
  · unfold Model.tblEntry
    rw [htbl]
    simpa [Model.keyV] using Val.apply_update_eq htotalTbl.1 (hmemKtbl k) vVal
  · intro k' hkk
    unfold Model.tblEntry
    rw [htbl]
    simp only [Model.keyV]
    exact Val.apply_update_ne htotalTbl.1 (by
      intro heq; apply hkk; exact keyV_inj (by simpa [Model.keyV] using heq)) vVal

theorem ef_outer_except_lookup {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envUpd : Env sizes A)
    (sv : V) (gO : Fin d) (idxDb : Nat) (o : Fin (sizes gO))
    (rhsExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.localVar idxDb) = Val.key ⟨gO, o⟩)
    (hupdShape : br.updates sv = .except (.var (.inl sv)) (.localVar idxDb) rhsExpr)
    (md : ElemFixedSpec d V) (hvar : md.var = sv) (houterMd : md.outerSort = some gO)
    (hmdTotal : m.efTotal s md) :
    (∀ o' : Fin (sizes gO), Val.isSet (Val.apply (s sv) (Val.key ⟨gO, o'⟩))) ∧
    (∀ o' : Fin (sizes gO),
      Val.apply (t sv) (Val.key ⟨gO, o'⟩) =
        if o' = o then
          evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push envUpd (Val.apply (s sv) (Val.key ⟨gO, o⟩))) rhsExpr
        else Val.apply (s sv) (Val.key ⟨gO, o'⟩)) := by
  have htot := hmdTotal
  unfold Model.efTotal at htot
  rw [houterMd] at htot
  have hsvOuter : Val.isSingleValuedFn (s sv) := by simpa [hvar] using htot.1
  have hdomOuter : Val.domain (s sv) = Val.groupSet (singleMask gO) := by
    simpa [hvar] using htot.2.1
  have hinnerSet : ∀ o' : Fin (sizes gO),
      Val.isSet (Val.apply (s sv) (Val.key ⟨gO, o'⟩)) := by
    intro o'
    simpa [hvar] using htot.2.2 o'
  have hmemOuterO : Val.mem (Val.key ⟨gO, o⟩) (Val.domain (s sv)) := by
    rw [hdomOuter]
    exact (Val.mem_groupSet_iff (singleMask gO) (Val.key ⟨gO, o⟩)).mpr
      ⟨⟨gO, o⟩, by simp [singleMask], rfl⟩
  have hmapsO : Val.mapsTo (s sv) (Val.key ⟨gO, o⟩)
      (Val.apply (s sv) (Val.key ⟨gO, o⟩)) :=
    Val.mapsTo_of_mem_domain hsvOuter hmemOuterO
  have hlkO := Val.fnLookup_unique hmapsO (fun w hw => hsvOuter.2 _ _ _ hw hmapsO)
  let rhsVal := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
    (push envUpd (Val.apply (s sv) (Val.key ⟨gO, o⟩))) rhsExpr
  have houterEval := eval_except_val m.sem.ops (m.liftS s) (m.liftS s) envUpd
    (.var (.inl sv)) (.localVar idxDb) rhsExpr
    (bv := s sv) (kv := Val.key (A := A) ⟨gO, o⟩)
    (old := Val.apply (s sv) (Val.key ⟨gO, o⟩))
    (val := rhsVal)
    (by rfl) hkeyO hsvOuter.1 hlkO (by
      change evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s sv) (Val.key ⟨gO, o⟩))) rhsExpr = rhsVal
      rfl)
  have htval : t sv = Val.update (s sv) (Val.key ⟨gO, o⟩) rhsVal := by
    rw [hupdFn sv, hupdShape, houterEval]
    simp only [hsvOuter.1, hlkO, ↓reduceIte]
  have hkeyNeO : ∀ o' : Fin (sizes gO), o' ≠ o →
      Val.key (A := A) ⟨gO, o'⟩ ≠ Val.key (A := A) ⟨gO, o⟩ := by
    intro o' hoo heq
    have hk := Val.key_inj heq
    cases hk
    exact hoo rfl
  refine ⟨hinnerSet, ?_⟩
  intro o'
  rw [htval]
  by_cases hoo : o' = o
  · subst o'
    rw [Val.apply_update_eq hsvOuter hmemOuterO]
    simp [rhsVal]
  · rw [Val.apply_update_ne hsvOuter (hkeyNeO o' hoo)]
    simp [hoo]

theorem witnessSetSound_add0 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) (keyPath valPath : List Nat)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hvne : vVal ≠ m.emptyV)
    (hupdShape : br.updates sv =
      .cup (.var (.inl sv)) (.setEnum [elemExpr]))
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (hcasesT : m.tblEntry s k = vVal ∨
          (m.tblEntry s k = m.emptyV ∧
            ∀ k' : Fin (sizes m.sp.gAlloc), m.tblEntry s k' ≠ vVal))
    (htotalTbl : m.tblTotal s) (hsetOld : Val.isSet (s sv))
    (hExtractKey : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr keyPath (.localVar 0) = true)
    (hExtractVal : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr valPath (shiftExpr 1 vExpr) = true)
    (hsound : m.witnessSetSoundFlat s sv keyPath valPath) :
    m.witnessSetSoundFlat t sv keyPath valPath := by
  let elemVal := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
    envUpd elemExpr
  have htval : t sv = Val.cup (s sv) (Val.set [elemVal]) := by
    rw [hupdFn sv, hupdShape, evalExpr_cup', evalExpr_setEnum_single']
    rfl
  have hkeyExtract : applyPathVal m.sem.ops elemVal keyPath = m.keyV k := by
    have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envUpd
      keyPath elemExpr (.localVar 0) hExtractKey
    have hk : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (.localVar 0) = m.keyV k := by
      simp only [evalExpr]
      rw [henvUpd]
      rfl
    rw [hk] at he
    simpa [elemVal, evalExpr] using he
  have hvalExtract : applyPathVal m.sem.ops elemVal valPath = vVal := by
    have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envUpd
      valPath elemExpr (shiftExpr 1 vExpr) hExtractVal
    have hs : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd
        (shiftExpr 1 vExpr) = vVal := by
      rw [hvdef, henvUpd]
      exact eval_shiftExpr_push1 m.sem.ops (m.liftS s) (m.liftS s) envPre (m.keyV k) vExpr
    rw [hs] at he
    simpa [elemVal, evalExpr] using he
  have ⟨hnewTblK, hnewTblOther⟩ := tblEntry_update_spec m s t k vVal htbl htotalTbl
  intro w hw k' hk
  rw [htval] at hw
  have hw' := (Val.mem_cup_iff hsetOld (Val.isSet_set _) w).mp hw
  rcases hw' with hold | hnew
  · have holdS := hsound w hold k' hk
    rcases holdS with ⟨hnzS, heqS⟩
    rcases hcasesT with hhit | ⟨hfree, hmiss⟩
    · by_cases hkk : k' = k
      · subst k'
        refine ⟨?_, ?_⟩
        · rw [hnewTblK]
          exact hvne
        · rw [hnewTblK, ← hhit]
          exact heqS
      · refine ⟨?_, ?_⟩
        · rw [hnewTblOther k' hkk]
          exact hnzS
        · rw [hnewTblOther k' hkk]
          exact heqS
    · by_cases hkk : k' = k
      · subst k'
        exact False.elim (hnzS hfree)
      · refine ⟨?_, ?_⟩
        · rw [hnewTblOther k' hkk]
          exact hnzS
        · rw [hnewTblOther k' hkk]
          exact heqS
  · rw [Val.mem_set_iff] at hnew
    simp only [List.mem_singleton] at hnew
    subst hnew
    have hkEq : m.keyV k' = m.keyV k := by
      rw [← hk, ← hkeyExtract]
    have hk'k : k' = k := keyV_inj hkEq
    subst hk'k
    refine ⟨?_, ?_⟩
    · rw [hnewTblK]
      exact hvne
    · rw [hnewTblK]
      exact hvalExtract.symm


/-! ### Section 8 proofs: set witness soundness (rem0) -/

theorem witnessSetSound_rem0 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envUpd : Env sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) (keyPath valPath : List Nat)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (hvne : vVal ≠ m.emptyV)
    (hupdShape : br.updates sv =
      .setMinus (.var (.inl sv)) (.setEnum [elemExpr]))
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (hcasesT : m.tblEntry s k = vVal ∨
          (m.tblEntry s k = m.emptyV ∧
            ∀ k' : Fin (sizes m.sp.gAlloc), m.tblEntry s k' ≠ vVal))
    (htotalTbl : m.tblTotal s)
    (hsound : m.witnessSetSoundFlat s sv keyPath valPath) :
    m.witnessSetSoundFlat t sv keyPath valPath := by
  let elemVal := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
    envUpd elemExpr
  have htval : t sv = Val.setMinus (s sv) (Val.set [elemVal]) := by
    rw [hupdFn sv, hupdShape, evalExpr_setMinus', evalExpr_setEnum_single']
    rfl
  have ⟨hnewTblK, hnewTblOther⟩ := tblEntry_update_spec m s t k vVal htbl htotalTbl
  intro w hw k' hk
  rw [htval] at hw
  have ⟨hold, _⟩ := (mem_setMinus_single (s sv) elemVal w).mp hw
  have holdS := hsound w hold k' hk
  rcases holdS with ⟨hnzS, heqS⟩
  rcases hcasesT with hhit | ⟨hfree, hmiss⟩
  · by_cases hkk : k' = k
    · subst k'
      refine ⟨?_, ?_⟩
      · rw [hnewTblK]
        exact hvne
      · rw [hnewTblK, ← hhit]
        exact heqS
    · refine ⟨?_, ?_⟩
      · rw [hnewTblOther k' hkk]
        exact hnzS
      · rw [hnewTblOther k' hkk]
        exact heqS
  · by_cases hkk : k' = k
    · subst k'
      exact False.elim (hnzS hfree)
    · refine ⟨?_, ?_⟩
      · rw [hnewTblOther k' hkk]
        exact hnzS
      · rw [hnewTblOther k' hkk]
        exact heqS


/-! ### Section 8 proofs: set witness soundness (broadcastAdd1) -/

theorem witnessSetSoundOuter_broadcastAdd1 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) (gO : Fin d) (msk : GroupMask d)
    (keyPath valPath : List Nat)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hvne : vVal ≠ m.emptyV)
    (hupdShape : br.updates sv =
      .fnConstruct (.groupSet msk)
        (.cup (.fnApp (.var (.inl sv)) (.localVar 0)) (.setEnum [elemExpr])))
    (hmaskEq : msk = singleMask gO)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (hcasesT : m.tblEntry s k = vVal ∨
          (m.tblEntry s k = m.emptyV ∧
            ∀ k' : Fin (sizes m.sp.gAlloc), m.tblEntry s k' ≠ vVal))
    (htotalTbl : m.tblTotal s)
    (hinnerSet : ∀ o : Fin (sizes gO),
      Val.isSet (Val.apply (s sv) (Val.key ⟨gO, o⟩)))
    (hExtractKey : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr keyPath (.localVar 1) = true)
    (hExtractVal : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr valPath (shiftExpr 2 vExpr) = true)
    (hsound : m.witnessSetSoundOuter s sv (gO := gO) keyPath valPath) :
    m.witnessSetSoundOuter t sv (gO := gO) keyPath valPath := by
  have ⟨hnewTblK, hnewTblOther⟩ := tblEntry_update_spec m s t k vVal htbl htotalTbl
  have htval : t sv = Val.fnConstruct (Val.groupSet (singleMask gO))
      (fun w => Val.cup (Val.apply (s sv) w)
        (Val.set [evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          (push envUpd w) elemExpr])) := by
    rw [hupdFn sv, hupdShape, hmaskEq]
    apply congrArg (Val.fnConstruct (Val.groupSet (singleMask gO)))
    funext w
    simp only [evalExprRec, evalExprListRec]
    rfl
  have hinnerEq : ∀ o : Fin (sizes gO),
      Val.apply (t sv) (Val.key ⟨gO, o⟩) =
        Val.cup (Val.apply (s sv) (Val.key ⟨gO, o⟩))
          (Val.set [evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push envUpd (Val.key ⟨gO, o⟩)) elemExpr]) := by
    intro o
    rw [htval, val_fnConstruct_groupSet_apply_gen gO _ o]
  intro o w hw k' hk
  rw [hinnerEq o] at hw
  have hw' := (Val.mem_cup_iff (hinnerSet o) (Val.isSet_set _) w).mp hw
  rcases hw' with hold | hnew
  · have holdS := hsound o w hold k' hk
    rcases holdS with ⟨hnzS, heqS⟩
    rcases hcasesT with hhit | ⟨hfree, hmiss⟩
    · by_cases hkk : k' = k
      · subst k'
        refine ⟨?_, ?_⟩
        · rw [hnewTblK]
          exact hvne
        · rw [hnewTblK, ← hhit]
          exact heqS
      · refine ⟨?_, ?_⟩
        · rw [hnewTblOther k' hkk]
          exact hnzS
        · rw [hnewTblOther k' hkk]
          exact heqS
    · by_cases hkk : k' = k
      · subst k'
        exact False.elim (hnzS hfree)
      · refine ⟨?_, ?_⟩
        · rw [hnewTblOther k' hkk]
          exact hnzS
        · rw [hnewTblOther k' hkk]
          exact heqS
  · rw [Val.mem_set_iff] at hnew
    simp only [List.mem_singleton] at hnew
    subst hnew
    let envO := push envUpd (Val.key ⟨gO, o⟩)
    let elemVal := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envO elemExpr
    have hkeyExtract : applyPathVal m.sem.ops elemVal keyPath = m.keyV k := by
      have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envO
        keyPath elemExpr (.localVar 1) hExtractKey
      have hk : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envO (.localVar 1) = m.keyV k := by
        simp only [envO, evalExpr, evalExprRec, push]
        rw [henvUpd]
        rfl
      rw [hk] at he
      simpa [elemVal, evalExpr] using he
    have hvalExtract : applyPathVal m.sem.ops elemVal valPath = vVal := by
      have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envO
        valPath elemExpr (shiftExpr 2 vExpr) hExtractVal
      have hs : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envO
          (shiftExpr 2 vExpr) = vVal := by
        rw [hvdef]
        have h := eval_shiftExpr_push2 m.sem.ops (m.liftS s) (m.liftS s) envPre
          (m.keyV k) (Val.key ⟨gO, o⟩) vExpr
        have heq : envO = push (push envPre (m.keyV k)) (Val.key ⟨gO, o⟩) := by
          simp only [envO, henvUpd]
        rw [heq]
        exact h
      rw [hs] at he
      simpa [elemVal, evalExpr] using he
    have hkEq : m.keyV k' = m.keyV k := by
      rw [← hk, ← hkeyExtract]
    have hk'k : k' = k := keyV_inj hkEq
    subst hk'k
    refine ⟨?_, ?_⟩
    · rw [hnewTblK]
      exact hvne
    · rw [hnewTblK]
      exact hvalExtract.symm


/-! ### Section 8 proofs: set witness soundness (singleAdd1) -/

theorem witnessSetSoundOuter_singleAdd1 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) (gO : Fin d) (idxDb : Nat) (o : Fin (sizes gO))
    (keyPath valPath : List Nat)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hvne : vVal ≠ m.emptyV)
    (hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.localVar idxDb) = Val.key ⟨gO, o⟩)
    (hupdShape : br.updates sv =
      .except (.var (.inl sv)) (.localVar idxDb)
        (.cup (.localVar 0) (.setEnum [elemExpr])))
    (hTotal : ∃ md ∈ m.sp.elemFixedVars, md.var = sv ∧ md.outerSort = some gO ∧
      m.efTotal s md ∧
      ∀ (a b : Fin (sizes m.sp.gAlloc))
        (ha : m.tblEntry s a = m.emptyV) (hb : m.tblEntry s b = m.emptyV),
        m.efFixedAt s md a b ha hb)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (hcasesT : m.tblEntry s k = vVal ∨
          (m.tblEntry s k = m.emptyV ∧
            ∀ k' : Fin (sizes m.sp.gAlloc), m.tblEntry s k' ≠ vVal))
    (htotalTbl : m.tblTotal s)
    (hExtractKey : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr keyPath (.localVar 1) = true)
    (hExtractVal : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr valPath (shiftExpr 2 vExpr) = true)
    (hsound : m.witnessSetSoundOuter s sv (gO := gO) keyPath valPath) :
    m.witnessSetSoundOuter t sv (gO := gO) keyPath valPath := by
  obtain ⟨md, _hmdmem, hvar, houterMd, hmdTotal, _hfix⟩ := hTotal
  let envPush := push envUpd (Val.apply (s sv) (Val.key ⟨gO, o⟩))
  let elemVal := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
    envPush elemExpr
  have ⟨hinnerSet, houtEq⟩ := ef_outer_except_lookup m s t br envUpd sv gO idxDb o
    (.cup (.localVar 0) (.setEnum [elemExpr])) hupdFn hkeyO hupdShape md hvar houterMd hmdTotal
  change ∀ o' : Fin (sizes gO),
      Val.apply (t sv) (Val.key ⟨gO, o'⟩) =
        if o' = o then
          Val.cup (Val.apply (s sv) (Val.key ⟨gO, o⟩)) (Val.set [elemVal])
        else Val.apply (s sv) (Val.key ⟨gO, o'⟩) at houtEq
  have ⟨hnewTblK, hnewTblOther⟩ := tblEntry_update_spec m s t k vVal htbl htotalTbl
  -- helper: old table soundness preservation
  have hpreserve : ∀ (k' : Fin (sizes m.sp.gAlloc)) (e : Val sizes A),
      m.tblEntry s k' ≠ m.emptyV →
      m.tblEntry s k' = applyPathVal m.sem.ops e valPath →
      m.tblEntry t k' ≠ m.emptyV ∧ m.tblEntry t k' = applyPathVal m.sem.ops e valPath := by
    intro k' e hnz heq
    have htab : m.tblEntry t k' ≠ m.emptyV ∧
        m.tblEntry t k' = m.tblEntry s k' := by
      rcases hcasesT with hhit | ⟨hfree, _⟩
      · by_cases hkk : k' = k
        · subst k'
          refine ⟨?_, ?_⟩
          · rw [hnewTblK]
            exact hvne
          · rw [hnewTblK, ← hhit]
        · refine ⟨?_, ?_⟩
          · rw [hnewTblOther k' hkk]
            exact hnz
          · rw [hnewTblOther k' hkk]
      · by_cases hkk : k' = k
        · subst k'
          exact False.elim (hnz hfree)
        · refine ⟨?_, ?_⟩
          · rw [hnewTblOther k' hkk]
            exact hnz
          · rw [hnewTblOther k' hkk]
    exact ⟨htab.1, htab.2.trans heq⟩
  intro o' w hw k' hk
  rw [houtEq o'] at hw
  by_cases hoo : o' = o
  · subst o
    simp only [↓reduceIte] at hw
    have hw' := (Val.mem_cup_iff (hinnerSet o') (Val.isSet_set _) w).mp hw
    rcases hw' with hold | hnew
    · have holdS := hsound o' w hold k' hk
      rcases holdS with ⟨hnzS, heqS⟩
      exact hpreserve k' w hnzS heqS
    · rw [Val.mem_set_iff] at hnew
      simp only [List.mem_singleton] at hnew
      subst hnew
      have hkeyExtract : applyPathVal m.sem.ops elemVal keyPath = m.keyV k := by
        have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envPush
          keyPath elemExpr (.localVar 1) hExtractKey
        have hk1 : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPush (.localVar 1) = m.keyV k := by
          simp only [envPush, push, evalExpr, evalExprRec]
          rw [henvUpd]
          rfl
        rw [hk1] at he
        simpa [elemVal, evalExpr] using he
      have hvalExtract : applyPathVal m.sem.ops elemVal valPath = vVal := by
        have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envPush
          valPath elemExpr (shiftExpr 2 vExpr) hExtractVal
        have hs : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPush
            (shiftExpr 2 vExpr) = vVal := by
          rw [hvdef]
          have h := eval_shiftExpr_push2 m.sem.ops (m.liftS s) (m.liftS s) envPre
            (m.keyV k) (Val.apply (s sv) (Val.key ⟨gO, o'⟩)) vExpr
          have heq : envPush = push (push envPre (m.keyV k))
              (Val.apply (s sv) (Val.key ⟨gO, o'⟩)) := by
            simp only [envPush, henvUpd]
          rw [heq]
          exact h
        rw [hs] at he
        simpa [elemVal, evalExpr] using he
      have hkEq : m.keyV k' = m.keyV k := by
        rw [← hk, ← hkeyExtract]
      have hk'k : k' = k := keyV_inj hkEq
      subst hk'k
      refine ⟨?_, ?_⟩
      · rw [hnewTblK]
        exact hvne
      · rw [hnewTblK]
        exact hvalExtract.symm
  · simp only [hoo, ↓reduceIte] at hw
    have holdS := hsound o' w hw k' hk
    rcases holdS with ⟨hnzS, heqS⟩
    exact hpreserve k' w hnzS heqS


/-! ### Section 8 proofs: set witness soundness (singleRem1) -/

theorem witnessSetSoundOuter_singleRem1 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envUpd : Env sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) (gO : Fin d) (idxDb : Nat) (o : Fin (sizes gO))
    (keyPath valPath : List Nat)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (hvne : vVal ≠ m.emptyV)
    (hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.localVar idxDb) = Val.key ⟨gO, o⟩)
    (hupdShape : br.updates sv =
      .except (.var (.inl sv)) (.localVar idxDb)
        (.setMinus (.localVar 0) (.setEnum [elemExpr])))
    (hTotal : ∃ md ∈ m.sp.elemFixedVars, md.var = sv ∧ md.outerSort = some gO ∧
      m.efTotal s md ∧
      ∀ (a b : Fin (sizes m.sp.gAlloc))
        (ha : m.tblEntry s a = m.emptyV) (hb : m.tblEntry s b = m.emptyV),
        m.efFixedAt s md a b ha hb)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (hcasesT : m.tblEntry s k = vVal ∨
          (m.tblEntry s k = m.emptyV ∧
            ∀ k' : Fin (sizes m.sp.gAlloc), m.tblEntry s k' ≠ vVal))
    (htotalTbl : m.tblTotal s)
    (hsound : m.witnessSetSoundOuter s sv (gO := gO) keyPath valPath) :
    m.witnessSetSoundOuter t sv (gO := gO) keyPath valPath := by
  obtain ⟨md, _hmdmem, hvar, houterMd, hmdTotal, _hfix⟩ := hTotal
  let envPush := push envUpd (Val.apply (s sv) (Val.key ⟨gO, o⟩))
  let elemVal := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
    envPush elemExpr
  have ⟨_hinnerSet, houtEq⟩ := ef_outer_except_lookup m s t br envUpd sv gO idxDb o
    (.setMinus (.localVar 0) (.setEnum [elemExpr])) hupdFn hkeyO hupdShape md hvar houterMd hmdTotal
  change ∀ o' : Fin (sizes gO),
      Val.apply (t sv) (Val.key ⟨gO, o'⟩) =
        if o' = o then
          Val.setMinus (Val.apply (s sv) (Val.key ⟨gO, o⟩)) (Val.set [elemVal])
        else Val.apply (s sv) (Val.key ⟨gO, o'⟩) at houtEq
  have ⟨hnewTblK, hnewTblOther⟩ := tblEntry_update_spec m s t k vVal htbl htotalTbl
  have hpreserve : ∀ (k' : Fin (sizes m.sp.gAlloc)) (e : Val sizes A),
      m.tblEntry s k' ≠ m.emptyV →
      m.tblEntry s k' = applyPathVal m.sem.ops e valPath →
      m.tblEntry t k' ≠ m.emptyV ∧ m.tblEntry t k' = applyPathVal m.sem.ops e valPath := by
    intro k' e hnz heq
    have htab : m.tblEntry t k' ≠ m.emptyV ∧
        m.tblEntry t k' = m.tblEntry s k' := by
      rcases hcasesT with hhit | ⟨hfree, _⟩
      · by_cases hkk : k' = k
        · subst k'
          refine ⟨?_, ?_⟩
          · rw [hnewTblK]
            exact hvne
          · rw [hnewTblK, ← hhit]
        · refine ⟨?_, ?_⟩
          · rw [hnewTblOther k' hkk]
            exact hnz
          · rw [hnewTblOther k' hkk]
      · by_cases hkk : k' = k
        · subst k'
          exact False.elim (hnz hfree)
        · refine ⟨?_, ?_⟩
          · rw [hnewTblOther k' hkk]
            exact hnz
          · rw [hnewTblOther k' hkk]
    exact ⟨htab.1, htab.2.trans heq⟩
  intro o' w hw k' hk
  rw [houtEq o'] at hw
  by_cases hoo : o' = o
  · subst o
    simp only [↓reduceIte] at hw
    have ⟨hold, _⟩ := (mem_setMinus_single (Val.apply (s sv) (Val.key ⟨gO, o'⟩)) elemVal w).mp hw
    have holdS := hsound o' w hold k' hk
    rcases holdS with ⟨hnzS, heqS⟩
    exact hpreserve k' w hnzS heqS
  · simp only [hoo, ↓reduceIte] at hw
    have holdS := hsound o' w hw k' hk
    rcases holdS with ⟨hnzS, heqS⟩
    exact hpreserve k' w hnzS heqS


/-! ### Section 8 proofs: set witness has-preservation (add0/rem0) -/

theorem witnessSetHas_add0 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) (keyPath valPath : List Nat)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hupdShape : br.updates sv =
      .cup (.var (.inl sv)) (.setEnum [elemExpr]))
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s) (hsetOld : Val.isSet (s sv))
    (hExtractKey : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr keyPath (.localVar 0) = true)
    (hExtractVal : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr valPath (shiftExpr 1 vExpr) = true)
    {k0 : Fin (sizes m.sp.gAlloc)}
    (hhas : m.witnessSetHas s sv none keyPath valPath k0) :
    m.witnessSetHas t sv none keyPath valPath k0 := by
  let elemVal := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
    envUpd elemExpr
  have htval : t sv = Val.cup (s sv) (Val.set [elemVal]) := by
    rw [hupdFn sv, hupdShape, evalExpr_cup', evalExpr_setEnum_single']
    rfl
  have hkeyExtract : applyPathVal m.sem.ops elemVal keyPath = m.keyV k := by
    have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envUpd
      keyPath elemExpr (.localVar 0) hExtractKey
    have hk : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (.localVar 0) = m.keyV k := by
      simp only [evalExpr]
      rw [henvUpd]
      rfl
    rw [hk] at he
    simpa [elemVal, evalExpr] using he
  have hvalExtract : applyPathVal m.sem.ops elemVal valPath = vVal := by
    have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envUpd
      valPath elemExpr (shiftExpr 1 vExpr) hExtractVal
    have hs : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd
        (shiftExpr 1 vExpr) = vVal := by
      rw [hvdef, henvUpd]
      exact eval_shiftExpr_push1 m.sem.ops (m.liftS s) (m.liftS s) envPre (m.keyV k) vExpr
    rw [hs] at he
    simpa [elemVal, evalExpr] using he
  have ⟨hnewTblK, hnewTblOther⟩ := tblEntry_update_spec m s t k vVal htbl htotalTbl
  unfold Model.witnessSetHas
  dsimp only
  by_cases hkk : k0 = k
  · subst k0
    refine ⟨elemVal, ?_, ?_, ?_⟩
    · rw [htval]
      exact (Val.mem_cup_iff hsetOld (Val.isSet_set _) elemVal).mpr (Or.inr
        ((Val.mem_set_iff elemVal [elemVal]).mpr (List.mem_singleton.mpr rfl)))
    · exact hkeyExtract
    · rw [hvalExtract, hnewTblK]
  · rcases hhas with ⟨w, hw, hkey, hval⟩
    refine ⟨w, ?_, hkey, ?_⟩
    · rw [htval]
      exact (Val.mem_cup_iff hsetOld (Val.isSet_set _) w).mpr (Or.inl hw)
    · rw [hnewTblOther k0 hkk, hval]

theorem witnessSetHas_rem0_keep {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envUpd : Env sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) (keyPath valPath : List Nat)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (hupdShape : br.updates sv =
      .setMinus (.var (.inl sv)) (.setEnum [elemExpr]))
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s)
    {k0 : Fin (sizes m.sp.gAlloc)}
    (hkeyNe : m.keyV k0 ≠ m.keyV k)
    (hElemKey : applyPathVal m.sem.ops
      (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        envUpd elemExpr) keyPath = m.keyV k)
    (hhas : m.witnessSetHas s sv none keyPath valPath k0) :
    m.witnessSetHas t sv none keyPath valPath k0 := by
  let elemVal := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
    envUpd elemExpr
  have htval : t sv = Val.setMinus (s sv) (Val.set [elemVal]) := by
    rw [hupdFn sv, hupdShape, evalExpr_setMinus', evalExpr_setEnum_single']
    rfl
  have hkk : k0 ≠ k := fun h => hkeyNe (by rw [h])
  have hnewTblOther : m.tblEntry t k0 = m.tblEntry s k0 :=
    (tblEntry_update_spec m s t k vVal htbl htotalTbl).2 k0 hkk
  unfold Model.witnessSetHas
  dsimp only
  rcases hhas with ⟨w, hw, hkey, hval⟩
  have hwNe : w ≠ elemVal := by
    intro hwe
    subst hwe
    have hkEq : m.keyV k0 = m.keyV k := by
      rw [← hkey, ← hElemKey]
    exact hkeyNe hkEq
  refine ⟨w, ?_, hkey, ?_⟩
  · rw [htval]
    exact (mem_setMinus_single (s sv) elemVal w).mpr ⟨hw, hwNe⟩
  · rw [hnewTblOther, hval]


/-! ### Section 8 proofs: outer set witness has-preservation (broadcastAdd1/singleAdd1/singleRem1) -/

theorem witnessSetHasOuter_broadcastAdd1 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) (gO : Fin d) (msk : GroupMask d) (o0 : Fin (sizes gO))
    (keyPath valPath : List Nat)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hupdShape : br.updates sv =
      .fnConstruct (.groupSet msk)
        (.cup (.fnApp (.var (.inl sv)) (.localVar 0)) (.setEnum [elemExpr])))
    (hmaskEq : msk = singleMask gO)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s)
    (hinnerSet : ∀ o : Fin (sizes gO),
      Val.isSet (Val.apply (s sv) (Val.key ⟨gO, o⟩)))
    (hExtractKey : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr keyPath (.localVar 1) = true)
    (hExtractVal : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr valPath (shiftExpr 2 vExpr) = true)
    {k0 : Fin (sizes m.sp.gAlloc)}
    (hhas : m.witnessSetHas s sv (some gO) keyPath valPath k0) :
    m.witnessSetHas t sv (some gO) keyPath valPath k0 := by
  have ⟨hnewTblK, hnewTblOther⟩ := tblEntry_update_spec m s t k vVal htbl htotalTbl
  have htval : t sv = Val.fnConstruct (Val.groupSet (singleMask gO))
      (fun w => Val.cup (Val.apply (s sv) w)
        (Val.set [evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          (push envUpd w) elemExpr])) := by
    rw [hupdFn sv, hupdShape, hmaskEq]
    apply congrArg (Val.fnConstruct (Val.groupSet (singleMask gO)))
    funext w
    simp only [evalExprRec, evalExprListRec]
    rfl
  have hinnerEq : ∀ o : Fin (sizes gO),
      Val.apply (t sv) (Val.key ⟨gO, o⟩) =
        Val.cup (Val.apply (s sv) (Val.key ⟨gO, o⟩))
          (Val.set [evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push envUpd (Val.key ⟨gO, o⟩)) elemExpr]) := by
    intro o
    rw [htval, val_fnConstruct_groupSet_apply_gen gO _ o]
  unfold Model.witnessSetHas
  dsimp only
  by_cases hkk : k0 = k
  · subst k0
    let envO := push envUpd (Val.key ⟨gO, o0⟩)
    let elemVal := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envO elemExpr
    refine ⟨o0, elemVal, ?_, ?_, ?_⟩
    · rw [hinnerEq o0]
      exact (Val.mem_cup_iff (hinnerSet o0) (Val.isSet_set _) elemVal).mpr (Or.inr
        ((Val.mem_set_iff elemVal [elemVal]).mpr (List.mem_singleton.mpr rfl)))
    · have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envO
        keyPath elemExpr (.localVar 1) hExtractKey
      have hk1 : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envO (.localVar 1) = m.keyV k := by
        simp only [envO, evalExpr, evalExprRec, push]
        rw [henvUpd]
        rfl
      rw [hk1] at he
      simpa [elemVal, evalExpr] using he
    · have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envO
        valPath elemExpr (shiftExpr 2 vExpr) hExtractVal
      have hs : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envO
          (shiftExpr 2 vExpr) = vVal := by
        rw [hvdef]
        have h := eval_shiftExpr_push2 m.sem.ops (m.liftS s) (m.liftS s) envPre
          (m.keyV k) (Val.key ⟨gO, o0⟩) vExpr
        have heq : envO = push (push envPre (m.keyV k)) (Val.key ⟨gO, o0⟩) := by
          simp only [envO, henvUpd]
        rw [heq]
        exact h
      rw [hs] at he
      rw [hnewTblK]
      simpa [elemVal, evalExpr] using he
  · rcases hhas with ⟨o, w, hw, hkey, hval⟩
    refine ⟨o, w, ?_, hkey, ?_⟩
    · rw [hinnerEq o]
      exact (Val.mem_cup_iff (hinnerSet o) (Val.isSet_set _) w).mpr (Or.inl hw)
    · rw [hnewTblOther k0 hkk, hval]

theorem witnessSetHasOuter_singleAdd1 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) (gO : Fin d) (idxDb : Nat) (o : Fin (sizes gO))
    (keyPath valPath : List Nat)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.localVar idxDb) = Val.key ⟨gO, o⟩)
    (hupdShape : br.updates sv =
      .except (.var (.inl sv)) (.localVar idxDb)
        (.cup (.localVar 0) (.setEnum [elemExpr])))
    (hTotal : ∃ md ∈ m.sp.elemFixedVars, md.var = sv ∧ md.outerSort = some gO ∧
      m.efTotal s md)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s)
    (hExtractKey : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr keyPath (.localVar 1) = true)
    (hExtractVal : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr valPath (shiftExpr 2 vExpr) = true)
    {k0 : Fin (sizes m.sp.gAlloc)}
    (hhas : m.witnessSetHas s sv (some gO) keyPath valPath k0) :
    m.witnessSetHas t sv (some gO) keyPath valPath k0 := by
  obtain ⟨md, _hmdmem, hvar, houterMd, hmdTotal⟩ := hTotal
  let envPush := push envUpd (Val.apply (s sv) (Val.key ⟨gO, o⟩))
  let elemVal := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
    envPush elemExpr
  have ⟨hinnerSet, houtEq⟩ := ef_outer_except_lookup m s t br envUpd sv gO idxDb o
    (.cup (.localVar 0) (.setEnum [elemExpr])) hupdFn hkeyO hupdShape md hvar houterMd hmdTotal
  change ∀ o' : Fin (sizes gO),
      Val.apply (t sv) (Val.key ⟨gO, o'⟩) =
        if o' = o then
          Val.cup (Val.apply (s sv) (Val.key ⟨gO, o⟩)) (Val.set [elemVal])
        else Val.apply (s sv) (Val.key ⟨gO, o'⟩) at houtEq
  have ⟨hnewTblK, hnewTblOther⟩ := tblEntry_update_spec m s t k vVal htbl htotalTbl
  unfold Model.witnessSetHas
  dsimp only
  by_cases hkk : k0 = k
  · subst k0
    refine ⟨o, elemVal, ?_, ?_, ?_⟩
    · rw [houtEq o]
      simp only [↓reduceIte]
      exact (Val.mem_cup_iff (hinnerSet o) (Val.isSet_set _) elemVal).mpr (Or.inr
        ((Val.mem_set_iff elemVal [elemVal]).mpr (List.mem_singleton.mpr rfl)))
    · have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envPush
        keyPath elemExpr (.localVar 1) hExtractKey
      have hk1 : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPush (.localVar 1) = m.keyV k := by
        simp only [envPush, push, evalExpr, evalExprRec]
        rw [henvUpd]
        rfl
      rw [hk1] at he
      simpa [elemVal, evalExpr] using he
    · have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envPush
        valPath elemExpr (shiftExpr 2 vExpr) hExtractVal
      have hs : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPush
          (shiftExpr 2 vExpr) = vVal := by
        rw [hvdef]
        have h := eval_shiftExpr_push2 m.sem.ops (m.liftS s) (m.liftS s) envPre
          (m.keyV k) (Val.apply (s sv) (Val.key ⟨gO, o⟩)) vExpr
        have heq : envPush = push (push envPre (m.keyV k))
            (Val.apply (s sv) (Val.key ⟨gO, o⟩)) := by
          simp only [envPush, henvUpd]
        rw [heq]
        exact h
      rw [hs] at he
      rw [hnewTblK]
      simpa [elemVal, evalExpr] using he
  · rcases hhas with ⟨o', w, hw, hkey, hval⟩
    refine ⟨o', w, ?_, hkey, ?_⟩
    · rw [houtEq o']
      by_cases hoo : o' = o
      · simp only [hoo, ↓reduceIte]
        have hw' : Val.mem w (Val.apply (s sv) (Val.key ⟨gO, o⟩)) := by
          simpa [hoo] using hw
        exact (Val.mem_cup_iff (hinnerSet o) (Val.isSet_set _) w).mpr (Or.inl hw')
      · simp only [hoo, ↓reduceIte]
        exact hw
    · rw [hnewTblOther k0 hkk, hval]

theorem witnessSetHasOuter_singleRem1_keep {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envUpd : Env sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) (gO : Fin d) (idxDb : Nat) (o : Fin (sizes gO))
    (keyPath valPath : List Nat)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.localVar idxDb) = Val.key ⟨gO, o⟩)
    (hupdShape : br.updates sv =
      .except (.var (.inl sv)) (.localVar idxDb)
        (.setMinus (.localVar 0) (.setEnum [elemExpr])))
    (hTotal : ∃ md ∈ m.sp.elemFixedVars, md.var = sv ∧ md.outerSort = some gO ∧
      m.efTotal s md)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s)
    {k0 : Fin (sizes m.sp.gAlloc)}
    (hkeyNe : m.keyV k0 ≠ m.keyV k)
    (hElemKey : applyPathVal m.sem.ops
      (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s sv) (Val.key ⟨gO, o⟩))) elemExpr)
      keyPath = m.keyV k)
    (hhas : m.witnessSetHas s sv (some gO) keyPath valPath k0) :
    m.witnessSetHas t sv (some gO) keyPath valPath k0 := by
  obtain ⟨md, _hmdmem, hvar, houterMd, hmdTotal⟩ := hTotal
  let envPush := push envUpd (Val.apply (s sv) (Val.key ⟨gO, o⟩))
  let elemVal := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
    envPush elemExpr
  have ⟨_hinnerSet, houtEq⟩ := ef_outer_except_lookup m s t br envUpd sv gO idxDb o
    (.setMinus (.localVar 0) (.setEnum [elemExpr])) hupdFn hkeyO hupdShape md hvar houterMd hmdTotal
  change ∀ o' : Fin (sizes gO),
      Val.apply (t sv) (Val.key ⟨gO, o'⟩) =
        if o' = o then
          Val.setMinus (Val.apply (s sv) (Val.key ⟨gO, o⟩)) (Val.set [elemVal])
        else Val.apply (s sv) (Val.key ⟨gO, o'⟩) at houtEq
  have hkk : k0 ≠ k := fun h => hkeyNe (by rw [h])
  have hnewTblOther : m.tblEntry t k0 = m.tblEntry s k0 :=
    (tblEntry_update_spec m s t k vVal htbl htotalTbl).2 k0 hkk
  unfold Model.witnessSetHas
  dsimp only
  rcases hhas with ⟨o', w, hw, hkey, hval⟩
  refine ⟨o', w, ?_, hkey, ?_⟩
  · rw [houtEq o']
    by_cases hoo : o' = o
    · simp only [hoo, ↓reduceIte]
      have hw' : Val.mem w (Val.apply (s sv) (Val.key ⟨gO, o⟩)) := by
        simpa [hoo] using hw
      have hwNe : w ≠ elemVal := by
        intro hwe
        subst hwe
        have hkEq : m.keyV k0 = m.keyV k := by
          rw [← hkey, ← hElemKey]
        exact hkeyNe hkEq
      exact (mem_setMinus_single (Val.apply (s sv) (Val.key ⟨gO, o⟩)) elemVal w).mpr
        ⟨hw', hwNe⟩
    · simp only [hoo, ↓reduceIte]
      exact hw
  · rw [hnewTblOther, hval]


/-! ### Section 8 proofs: table-case and witness-key extraction helpers -/

theorem table_cases_of_allocKey {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s : State V sizes A)
    {k : Fin (sizes m.sp.gAlloc)} {vVal : Val sizes A}
    (hk : allocKey m.sp.gAlloc m.sem.valRank (s m.sp.tblVar) m.emptyV vVal = some k) :
    m.tblEntry s k = vVal ∨
      (m.tblEntry s k = m.emptyV ∧
        ∀ k' : Fin (sizes m.sp.gAlloc), m.tblEntry s k' ≠ vVal) := by
  rcases allocKey_spec m.sp.gAlloc m.sem.valRank (s m.sp.tblVar) m.emptyV vVal hk with
    hhit | ⟨hmiss, hfree⟩
  · left
    simpa [Model.tblEntry, Model.keyV] using hhit
  · right
    exact ⟨by simpa [Model.tblEntry, Model.keyV] using hfree,
      fun k' => by simpa [Model.tblEntry, Model.keyV] using hmiss k'⟩

theorem formProvesEq_applyPath_key {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A) (env : Env sizes A)
    (elemExpr : Expr d (ExtVar V consts.length)) (keyPath : List Nat)
    (idx : Nat) {guard : Form d (ExtVar V consts.length)}
    (hpost : evalForm m.sem.ops (m.liftS s) (m.liftS t) env guard)
    (hcheck : @formProvesEq d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      (applyPathExpr elemExpr keyPath) (.localVar idx) guard = true) :
    applyPathVal m.sem.ops
      (evalExprRec m.sem.ops (m.liftS s) (m.liftS t) (fun _ => Val.err) env elemExpr)
      keyPath =
      evalExprRec m.sem.ops (m.liftS s) (m.liftS t) (fun _ => Val.err) env (.localVar idx) := by
  have heq := formProvesEq_sound_ext m.sem.ops (m.liftS s) (m.liftS t) env
    (applyPathExpr elemExpr keyPath) (.localVar idx) hcheck hpost
  have heval := applyPathExpr_eval m.sem.ops (m.liftS s) (m.liftS t) env keyPath elemExpr
  change evalExpr m.sem.ops (m.liftS s) (m.liftS t) env (applyPathExpr elemExpr keyPath) =
    evalExpr m.sem.ops (m.liftS s) (m.liftS t) env (.localVar idx) at heq
  rw [heval] at heq
  simpa [evalExpr] using heq


/-! ### Section 8 proofs: witness map source soundness across steps -/

theorem mapSource_stepSound {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (mv : V) (outer : Option (Fin d)) (valPath : List Nat) (sent : Nat)
    (hrel : m.StepBranchRel s t br)
    (hupdTbl : (match br.allocVal with
      | none => exprEqb (br.updates m.sp.tblVar) (.var (.inl m.sp.tblVar))
      | some vExpr => exprNeqAtom m.sp.emptyAtom br.preGuard vExpr &&
          exprEqb (br.updates m.sp.tblVar)
            (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr))) = true)
    (htotal : m.tblTotal s) (hmap : m.mapDefaultsHold s)
    (hcheck : (checkMapWitnessStep sizes br mv outer valPath sent).1 = true)
    (hmd : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = outer ∧
      md.defaultAtom = sent)
    (hsound : m.witnessMapSound s mv outer valPath sent) :
    m.witnessMapSound t mv outer valPath sent := by
  obtain ⟨md, hmdmem, hvar, houterMd, hdef⟩ := hmd
  have hmapMdTotal : m.mdTotal s md := (hmap md hmdmem).1
  cases halloc : br.allocVal with
  | none =>
    have hupdTbl' := hupdTbl
    simp only [halloc] at hupdTbl'
    simp only [halloc, checkMapWitnessStep] at hcheck
    obtain ⟨envPre, envUpd, hbounds, hpre, henvUpd, hpost, hupdFn, htblEq⟩ :=
      step_none_tbl_update m s t br hrel halloc hupdTbl' 
    have htblT : t m.sp.tblVar = s m.sp.tblVar ∨
        ∃ (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A),
          t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal ∧
          vVal ≠ m.emptyV ∧
          (m.tblEntry s k = vVal ∨
            (m.tblEntry s k = m.emptyV ∧
              ∀ k' : Fin (sizes m.sp.gAlloc), m.tblEntry s k' ≠ vVal)) := Or.inl htblEq
    exact mapWitnessSound_unchanged m s t br envUpd hupdFn mv outer valPath sent
      hcheck htblT htotal hmap md hmdmem hvar houterMd hdef hsound
  | some vExpr =>
    have hupdTbl' := hupdTbl
    simp only [halloc, Bool.and_eq_true] at hupdTbl'
    rcases hupdTbl' with ⟨hne, hupdEq⟩
    obtain ⟨envPre, envUpd, k, vVal, hbounds, hpre, hvdef, hvne, hkalloc,
      henvUpd, hpost, hupdFn, htbl⟩ :=
      step_some_tbl_update m s t br vExpr hrel halloc hne hupdEq htotal
    have hcasesT := table_cases_of_allocKey m s hkalloc
    have htblT : t m.sp.tblVar = s m.sp.tblVar ∨
        ∃ (k' : Fin (sizes m.sp.gAlloc)) (vVal' : Val sizes A),
          t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k') vVal' ∧
          vVal' ≠ m.emptyV ∧
          (m.tblEntry s k' = vVal' ∨
            (m.tblEntry s k' = m.emptyV ∧
              ∀ k'' : Fin (sizes m.sp.gAlloc), m.tblEntry s k'' ≠ vVal')) :=
      Or.inr ⟨k, vVal, htbl, hvne, hcasesT⟩
    unfold checkMapWitnessStep at hcheck
    simp only [halloc] at hcheck
    cases hclass : classifyMapUpd mv outer true br.bounds (br.updates mv) with
    | none => simp [hclass] at hcheck
    | some kind =>
      cases kind with
      | unchanged =>
        have hupdEq' := classifyMapUpd_unchanged hclass
        exact mapWitnessSound_unchanged m s t br envUpd hupdFn mv outer valPath sent
          hupdEq' htblT htotal hmap md hmdmem hvar houterMd hdef hsound
      | single0 valExpr =>
        obtain ⟨houterEq, _hallocBool, v, hshape, hv⟩ := classifyMapUpd_single0 hclass
        subst v
        simp only [hclass] at hcheck
        simp only [Bool.and_eq_true] at hcheck
        rcases hcheck with ⟨hExtract, hGuardNeq⟩
        have hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = none ∧
            m.mdTotal s md :=
          ⟨md, hmdmem, hvar, houterMd.trans houterEq, hmapMdTotal⟩
        have hsoundS : m.witnessMapSound s mv none valPath sent := by
          simpa [houterEq] using hsound
        have hres := mapWitnessSound_single0 m s t br envPre envUpd vExpr k vVal mv
          valPath sent valExpr hupdFn henvUpd hvdef hpre hpost hshape hTotal htbl
          htotal hExtract hGuardNeq hsoundS
        simpa [houterEq] using hres
      | broadcast1 gO valExpr =>
        obtain ⟨houterEq, _hallocBool, msk, v, hshape, _hmask, hv⟩ :=
          classifyMapUpd_broadcast1 hclass
        subst v
        simp only [hclass] at hcheck
        simp only [Bool.and_eq_true] at hcheck
        rcases hcheck with ⟨hExtract, hGuardNeq⟩
        have houterMd' : md.outerSort = some gO := houterMd.trans houterEq
        have hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = some gO ∧
            m.mdTotal s md :=
          ⟨md, hmdmem, hvar, houterMd', hmapMdTotal⟩
        have hsoundS : m.witnessMapSound s mv (some gO) valPath sent := by
          simpa [houterEq] using hsound
        have hres := mapWitnessSound_broadcast1 m s t br envPre envUpd vExpr k vVal mv gO
          msk valPath sent valExpr hupdFn henvUpd hvdef hshape _hmask hTotal htbl
          htotal hExtract hsoundS
        simpa [houterEq] using hres
      | single1 idx valExpr =>
        obtain ⟨_hallocBool, gOuter, v1, idxDb, houtEq, hshape, hv1,
          hidxpos, hbound, hidxeq⟩ := classifyMapUpd_single1 hclass
        subst v1
        simp only [hclass] at hcheck
        simp only [Bool.and_eq_true] at hcheck
        rcases hcheck with ⟨hExtract, hGuardNeq⟩
        have hidxlt : idxDb - 1 < br.bounds.length := isBoundOfSort_lt hbound
        obtain ⟨o, ho⟩ := isBoundOfSort_value m s hbounds hidxlt hbound
        have hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            envUpd (.localVar idxDb) = Val.key ⟨gOuter, o⟩ := by
          simp only [evalExprRec]
          rw [henvUpd]
          have hid : idxDb = (idxDb - 1) + 1 := by omega
          rw [hid]
          simp only [push]
          exact ho
        have houterMd' : md.outerSort = some gOuter := houterMd.trans houtEq
        have hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = some gOuter ∧
            md.defaultAtom = sent ∧ m.mdTotal s md :=
          ⟨md, hmdmem, hvar, houterMd', hdef, hmapMdTotal⟩
        have hsoundS : m.witnessMapSound s mv (some gOuter) valPath sent := by
          simpa [houtEq] using hsound
        have hres := mapWitnessSound_single1 m s t br envPre envUpd vExpr k vVal mv
          gOuter idxDb o valPath sent valExpr hupdFn henvUpd hvdef hkeyO hshape
          hTotal hmap htbl htblT htotal hExtract hsoundS
        simpa [houtEq] using hres


/-! ### Section 8 proofs: witness set source soundness across steps -/

theorem tbl_preserve_of_update {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (hvne : vVal ≠ m.emptyV)
    (hcasesT : m.tblEntry s k = vVal ∨
      (m.tblEntry s k = m.emptyV ∧
        ∀ k' : Fin (sizes m.sp.gAlloc), m.tblEntry s k' ≠ vVal))
    (htotalTbl : m.tblTotal s)
    {k' : Fin (sizes m.sp.gAlloc)} {e : Val sizes A} (valPath : List Nat)
    (hnzS : m.tblEntry s k' ≠ m.emptyV)
    (heqS : m.tblEntry s k' = applyPathVal m.sem.ops e valPath) :
    m.tblEntry t k' ≠ m.emptyV ∧
      m.tblEntry t k' = applyPathVal m.sem.ops e valPath := by
  have ⟨hnewTblK, hnewTblOther⟩ := tblEntry_update_spec m s t k vVal htbl htotalTbl
  have htab : m.tblEntry t k' ≠ m.emptyV ∧ m.tblEntry t k' = m.tblEntry s k' := by
    rcases hcasesT with hhit | ⟨hfree, _⟩
    · by_cases hkk : k' = k
      · subst k'
        refine ⟨?_, ?_⟩
        · rw [hnewTblK]
          exact hvne
        · rw [hnewTblK, ← hhit]
      · refine ⟨?_, ?_⟩
        · rw [hnewTblOther k' hkk]
          exact hnzS
        · rw [hnewTblOther k' hkk]
    · by_cases hkk : k' = k
      · subst k'
        exact False.elim (hnzS hfree)
      · refine ⟨?_, ?_⟩
        · rw [hnewTblOther k' hkk]
          exact hnzS
        · rw [hnewTblOther k' hkk]
  exact ⟨htab.1, htab.2.trans heqS⟩

theorem witnessSetSoundFlat_keep {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) (keyPath valPath : List Nat)
    (htval : t sv = s sv)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (hvne : vVal ≠ m.emptyV)
    (hcasesT : m.tblEntry s k = vVal ∨
      (m.tblEntry s k = m.emptyV ∧
        ∀ k' : Fin (sizes m.sp.gAlloc), m.tblEntry s k' ≠ vVal))
    (htotalTbl : m.tblTotal s)
    (hsound : m.witnessSetSoundFlat s sv keyPath valPath) :
    m.witnessSetSoundFlat t sv keyPath valPath := by
  intro w hw k' hk
  have hwS : Val.mem w (s sv) := by rwa [htval] at hw
  rcases hsound w hwS k' hk with ⟨hnzS, heqS⟩
  exact tbl_preserve_of_update m s t k vVal htbl hvne hcasesT htotalTbl valPath hnzS heqS

theorem witnessSetSoundOuter_keep {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) {gO : Fin d} (keyPath valPath : List Nat)
    (htval : t sv = s sv)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (hvne : vVal ≠ m.emptyV)
    (hcasesT : m.tblEntry s k = vVal ∨
      (m.tblEntry s k = m.emptyV ∧
        ∀ k' : Fin (sizes m.sp.gAlloc), m.tblEntry s k' ≠ vVal))
    (htotalTbl : m.tblTotal s)
    (hsound : m.witnessSetSoundOuter s sv (gO := gO) keyPath valPath) :
    m.witnessSetSoundOuter t sv (gO := gO) keyPath valPath := by
  intro o w hw k' hk
  have hwS : Val.mem w (Val.apply (s sv) (Val.key ⟨gO, o⟩)) := by
    rw [htval] at hw
    exact hw
  rcases hsound o w hwS k' hk with ⟨hnzS, heqS⟩
  exact tbl_preserve_of_update m s t k vVal htbl hvne hcasesT htotalTbl valPath hnzS heqS

theorem witnessSetSoundFlat_tableUnchanged {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (sv : V) (keyPath valPath : List Nat)
    (htval : t sv = s sv) (htbl : t m.sp.tblVar = s m.sp.tblVar)
    (hsound : m.witnessSetSoundFlat s sv keyPath valPath) :
    m.witnessSetSoundFlat t sv keyPath valPath := by
  intro w hw k' hk
  have hwS : Val.mem w (s sv) := by rwa [htval] at hw
  have hres := hsound w hwS k' hk
  have hentry : m.tblEntry t k' = m.tblEntry s k' := by
    unfold Model.tblEntry
    rw [htbl]
  exact ⟨by rw [hentry]; exact hres.1, by rw [hentry]; exact hres.2⟩

theorem witnessSetSoundOuter_tableUnchanged {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (sv : V) {gO : Fin d} (keyPath valPath : List Nat)
    (htval : t sv = s sv) (htbl : t m.sp.tblVar = s m.sp.tblVar)
    (hsound : m.witnessSetSoundOuter s sv (gO := gO) keyPath valPath) :
    m.witnessSetSoundOuter t sv (gO := gO) keyPath valPath := by
  intro o w hw k' hk
  have hwS : Val.mem w (Val.apply (s sv) (Val.key ⟨gO, o⟩)) := by
    rw [htval] at hw
    exact hw
  have hres := hsound o w hwS k' hk
  have hentry : m.tblEntry t k' = m.tblEntry s k' := by
    unfold Model.tblEntry
    rw [htbl]
  exact ⟨by rw [hentry]; exact hres.1, by rw [hentry]; exact hres.2⟩

namespace Model
def witnessSetSoundAt {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s : State V sizes A)
    (v : V) (outer : Option (Fin d)) (keyPath valPath : List Nat) : Prop :=
  match outer with
  | none => m.witnessSetSoundFlat s v keyPath valPath
  | some gO => m.witnessSetSoundOuter s v (gO := gO) keyPath valPath
end Model

theorem witnessSetSource_stepSound {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (sv : V) (outer : Option (Fin d)) (keyPath valPath : List Nat)
    (hasMapWitnessForH : Bool)
    (hrel : m.StepBranchRel s t br)
    (hupdTbl : (match br.allocVal with
      | none => exprEqb (br.updates m.sp.tblVar) (.var (.inl m.sp.tblVar))
      | some vExpr => exprNeqAtom m.sp.emptyAtom br.preGuard vExpr &&
          exprEqb (br.updates m.sp.tblVar)
            (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr))) = true)
    (htotal : m.tblTotal s) (helem : m.elemFixedHold s)
    (hcheck : (checkSetWitnessStep sizes br sv outer keyPath valPath hasMapWitnessForH).1 = true)
    (hef : ∃ ef ∈ m.sp.elemFixedVars, ef.var = sv ∧ ef.outerSort = outer)
    (hsound : m.witnessSetSoundAt s sv outer keyPath valPath) :
    m.witnessSetSoundAt t sv outer keyPath valPath := by
  obtain ⟨ef, hefmem, hvar, houterEf⟩ := hef
  have hhold := helem ef hefmem
  cases hout : outer with
  | none =>
    simp only [Model.witnessSetSoundAt, hout] at hsound ⊢
    simp only [hout] at houterEf
    have houtEf : ef.outerSort = none := houterEf
    have hsetOld : Val.isSet (s sv) := by
      have ht := hhold.1
      unfold Model.efTotal at ht
      rw [houtEf] at ht
      simpa [hvar] using ht
    cases halloc : br.allocVal with
    | none =>
      have hupdTbl' := hupdTbl
      simp only [halloc] at hupdTbl'
      simp only [halloc, checkSetWitnessStep] at hcheck
      obtain ⟨envPre, envUpd, hbounds, hpre, henvUpd, hpost, hupdFn, htblEq⟩ :=
        step_none_tbl_update m s t br hrel halloc hupdTbl'
      have hupdEq' : br.updates sv = .var (.inl sv) :=
        exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hcheck
      have htval : t sv = s sv := by
        rw [hupdFn sv, hupdEq']; rfl
      exact witnessSetSoundFlat_tableUnchanged m s t sv keyPath valPath htval htblEq hsound
    | some vExpr =>
      have hupdTbl' := hupdTbl
      simp only [halloc, Bool.and_eq_true] at hupdTbl'
      rcases hupdTbl' with ⟨hne, hupdEq⟩
      obtain ⟨envPre, envUpd, k, vVal, hbounds, hpre, hvdef, hvne, hkalloc,
        henvUpd, hpost, hupdFn, htbl⟩ :=
        step_some_tbl_update m s t br vExpr hrel halloc hne hupdEq htotal
      have hcasesT := table_cases_of_allocKey m s hkalloc
      unfold checkSetWitnessStep at hcheck
      simp only [halloc] at hcheck
      cases hclass : classifySetUpd sv outer true br.bounds (br.updates sv) with
      | none => simp [hclass] at hcheck
      | some kind =>
        cases kind with
        | unchanged =>
          have hupdExpr := classifySetUpd_unchanged hclass
          have hupdEq' : br.updates sv = .var (.inl sv) :=
            exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hupdExpr
          have htval : t sv = s sv := by
            rw [hupdFn sv, hupdEq']; rfl
          exact witnessSetSoundFlat_keep m s t k vVal sv keyPath valPath htval
            htbl hvne hcasesT htotal hsound
        | add0 elemExpr =>
          obtain ⟨houter0, v, hshape, hv⟩ := classifySetUpd_add0 hclass
          subst v
          simp only [hclass] at hcheck
          simp only [Bool.and_eq_true] at hcheck
          rcases hcheck with ⟨hExtractKey, hExtractVal⟩
          exact witnessSetSound_add0 m s t br envPre envUpd vExpr k vVal sv
            keyPath valPath elemExpr hupdFn henvUpd hvdef hvne hshape htbl hcasesT
            htotal hsetOld hExtractKey hExtractVal hsound
        | rem0 elemExpr =>
          obtain ⟨houter0, v, hshape, hv⟩ := classifySetUpd_rem0 hclass
          subst v
          exact witnessSetSound_rem0 m s t br envUpd k vVal sv keyPath valPath
            elemExpr hupdFn hvne hshape htbl hcasesT htotal hsound
        | broadcastAdd1 gOuter elemExpr =>
          obtain ⟨houterS, msk, v, hshape, hmask, hv⟩ :=
            classifySetUpd_broadcastAdd1 hclass
          subst v
          rw [hout] at houterS
          simp at houterS
        | singleAdd1 idx elemExpr =>
          obtain ⟨gOuter, v1, idxDb, houterS, hshape, hv1, hidxcond, hbound, hidxeq⟩ :=
            classifySetUpd_singleAdd1 hclass
          subst v1
          rw [hout] at houterS
          simp at houterS
        | singleRem1 idx elemExpr =>
          obtain ⟨gOuter, v1, idxDb, houterS, hshape, hv1, hidxcond, hbound, hidxeq⟩ :=
            classifySetUpd_singleRem1 hclass
          subst v1
          rw [hout] at houterS
          simp at houterS
  | some gO =>
    simp only [Model.witnessSetSoundAt, hout] at hsound ⊢
    simp only [hout] at houterEf
    have houtEf : ef.outerSort = some gO := houterEf
    have htotEf := hhold.1
    unfold Model.efTotal at htotEf
    rw [houtEf] at htotEf
    have hinnerSet : ∀ o : Fin (sizes gO),
        Val.isSet (Val.apply (s sv) (Val.key ⟨gO, o⟩)) := by
      intro o
      simpa [hvar] using htotEf.2.2 o
    cases halloc : br.allocVal with
    | none =>
      have hupdTbl' := hupdTbl
      simp only [halloc] at hupdTbl'
      simp only [halloc, checkSetWitnessStep] at hcheck
      obtain ⟨envPre, envUpd, hbounds, hpre, henvUpd, hpost, hupdFn, htblEq⟩ :=
        step_none_tbl_update m s t br hrel halloc hupdTbl'
      have hupdEq' : br.updates sv = .var (.inl sv) :=
        exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hcheck
      have htval : t sv = s sv := by
        rw [hupdFn sv, hupdEq']; rfl
      exact witnessSetSoundOuter_tableUnchanged m s t sv (gO := gO) keyPath valPath
        htval htblEq hsound
    | some vExpr =>
      have hupdTbl' := hupdTbl
      simp only [halloc, Bool.and_eq_true] at hupdTbl'
      rcases hupdTbl' with ⟨hne, hupdEq⟩
      obtain ⟨envPre, envUpd, k, vVal, hbounds, hpre, hvdef, hvne, hkalloc,
        henvUpd, hpost, hupdFn, htbl⟩ :=
        step_some_tbl_update m s t br vExpr hrel halloc hne hupdEq htotal
      have hcasesT := table_cases_of_allocKey m s hkalloc
      unfold checkSetWitnessStep at hcheck
      simp only [halloc] at hcheck
      cases hclass : classifySetUpd sv outer true br.bounds (br.updates sv) with
      | none => simp [hclass] at hcheck
      | some kind =>
        cases kind with
        | unchanged =>
          have hupdExpr := classifySetUpd_unchanged hclass
          have hupdEq' : br.updates sv = .var (.inl sv) :=
            exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hupdExpr
          have htval : t sv = s sv := by
            rw [hupdFn sv, hupdEq']; rfl
          exact witnessSetSoundOuter_keep m s t k vVal sv (gO := gO) keyPath valPath
            htval htbl hvne hcasesT htotal hsound
        | add0 elemExpr =>
          obtain ⟨houter0, v, hshape, hv⟩ := classifySetUpd_add0 hclass
          subst v
          rw [hout] at houter0
          simp at houter0
        | rem0 elemExpr =>
          obtain ⟨houter0, v, hshape, hv⟩ := classifySetUpd_rem0 hclass
          subst v
          rw [hout] at houter0
          simp at houter0
        | broadcastAdd1 gOuter elemExpr =>
          obtain ⟨houterS, msk, v, hshape, hmask, hv⟩ :=
            classifySetUpd_broadcastAdd1 hclass
          subst v
          rw [hout] at houterS
          injection houterS with hgEq
          subst hgEq
          simp only [hclass] at hcheck
          simp only [Bool.and_eq_true] at hcheck
          rcases hcheck with ⟨hExtractKey, hExtractVal⟩
          have hmaskEq := maskEqb_sound hmask
          exact witnessSetSoundOuter_broadcastAdd1 m s t br envPre envUpd vExpr k vVal
            sv gO msk keyPath valPath elemExpr hupdFn henvUpd hvdef hvne hshape hmaskEq
            htbl hcasesT htotal hinnerSet hExtractKey hExtractVal hsound
        | singleAdd1 idx elemExpr =>
          obtain ⟨gOuter, v1, idxDb, houterS, hshape, hv1, hidxcond, hbound, hidxeq⟩ :=
            classifySetUpd_singleAdd1 hclass
          subst v1
          rw [hout] at houterS
          injection houterS with hgEq
          subst hgEq
          simp only [hclass] at hcheck
          simp only [Bool.and_eq_true] at hcheck
          rcases hcheck with ⟨hExtractKey, hExtractVal⟩
          have hidxcond0 : 1 ≤ idxDb := by simpa using hidxcond
          have hbound0 : isBoundOfSort br.bounds gO (idxDb - 1) = true := by
            simpa using hbound
          have hidxlt : idxDb - 1 < br.bounds.length := isBoundOfSort_lt hbound0
          obtain ⟨o, ho⟩ := isBoundOfSort_value m s hbounds hidxlt hbound0
          have hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
              envUpd (.localVar idxDb) = Val.key ⟨gO, o⟩ := by
            simp only [evalExprRec]
            rw [henvUpd]
            have hid : idxDb = (idxDb - 1) + 1 := by omega
            rw [hid]
            simp only [push]
            exact ho
          have hTotal : ∃ md ∈ m.sp.elemFixedVars, md.var = sv ∧ md.outerSort = some gO ∧
              m.efTotal s md ∧
              ∀ (a b : Fin (sizes m.sp.gAlloc))
                (ha : m.tblEntry s a = m.emptyV) (hb : m.tblEntry s b = m.emptyV),
                m.efFixedAt s md a b ha hb :=
            ⟨ef, hefmem, hvar, houtEf, hhold.1, hhold.2⟩
          exact witnessSetSoundOuter_singleAdd1 m s t br envPre envUpd vExpr k vVal
            sv gO idxDb o keyPath valPath elemExpr hupdFn henvUpd hvdef hvne hkeyO
            hshape hTotal htbl hcasesT htotal hExtractKey hExtractVal hsound
        | singleRem1 idx elemExpr =>
          obtain ⟨gOuter, v1, idxDb, houterS, hshape, hv1, hidxcond, hbound, hidxeq⟩ :=
            classifySetUpd_singleRem1 hclass
          subst v1
          rw [hout] at houterS
          injection houterS with hgEq
          subst hgEq
          have hidxcond0 : 1 ≤ idxDb := by simpa using hidxcond
          have hbound0 : isBoundOfSort br.bounds gO (idxDb - 1) = true := by
            simpa using hbound
          have hidxlt : idxDb - 1 < br.bounds.length := isBoundOfSort_lt hbound0
          obtain ⟨o, ho⟩ := isBoundOfSort_value m s hbounds hidxlt hbound0
          have hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
              envUpd (.localVar idxDb) = Val.key ⟨gO, o⟩ := by
            simp only [evalExprRec]
            rw [henvUpd]
            have hid : idxDb = (idxDb - 1) + 1 := by omega
            rw [hid]
            simp only [push]
            exact ho
          have hTotal : ∃ md ∈ m.sp.elemFixedVars, md.var = sv ∧ md.outerSort = some gO ∧
              m.efTotal s md ∧
              ∀ (a b : Fin (sizes m.sp.gAlloc))
                (ha : m.tblEntry s a = m.emptyV) (hb : m.tblEntry s b = m.emptyV),
                m.efFixedAt s md a b ha hb :=
            ⟨ef, hefmem, hvar, houtEf, hhold.1, hhold.2⟩
          exact witnessSetSoundOuter_singleRem1 m s t br envUpd k vVal sv gO idxDb o
            keyPath valPath elemExpr hupdFn hvne hkeyO hshape hTotal htbl hcasesT
            htotal hsound


/-! ### Section 8 proofs: witness map source has-preservation across steps -/

theorem mapSource_stepHas {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (mv : V) (outer : Option (Fin d)) (valPath : List Nat) (sent : Nat)
    (hrel : m.StepBranchRel s t br)
    (hupdTbl : (match br.allocVal with
      | none => exprEqb (br.updates m.sp.tblVar) (.var (.inl m.sp.tblVar))
      | some vExpr => exprNeqAtom m.sp.emptyAtom br.preGuard vExpr &&
          exprEqb (br.updates m.sp.tblVar)
            (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr))) = true)
    (htotal : m.tblTotal s) (hmap : m.mapDefaultsHold s)
    (hcheck : (checkMapWitnessStep sizes br mv outer valPath sent).1 = true)
    (hmd : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = outer ∧
      md.defaultAtom = sent)
    (hnonempty : ∀ g : Fin d, outer = some g → 0 < sizes g)
    (hsound : m.witnessMapSound s mv outer valPath sent)
    {k0 : Fin (sizes m.sp.gAlloc)}
    (hhas : m.witnessMapHas s mv outer valPath sent k0) :
    m.witnessMapHas t mv outer valPath sent k0 := by
  obtain ⟨md, hmdmem, hvar, houterMd, hdef⟩ := hmd
  have hmapMdTotal : m.mdTotal s md := (hmap md hmdmem).1
  cases halloc : br.allocVal with
  | none =>
    have hupdTbl' := hupdTbl
    simp only [halloc] at hupdTbl'
    obtain ⟨envPre, envUpd, hbounds, hpre, henvUpd, hpost, hupdFn, htblEq⟩ :=
      step_none_tbl_update m s t br hrel halloc hupdTbl'
    simp only [halloc, checkMapWitnessStep] at hcheck
    have htblT : t m.sp.tblVar = s m.sp.tblVar ∨
        ∃ (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A),
          t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal ∧
          vVal ≠ m.emptyV ∧
          (m.tblEntry s k = vVal ∨
            (m.tblEntry s k = m.emptyV ∧
              ∀ k' : Fin (sizes m.sp.gAlloc), m.tblEntry s k' ≠ vVal)) := Or.inl htblEq
    exact witnessMapHas_unchanged m s t br envUpd hupdFn mv outer valPath sent
      hcheck htblT htotal hmap md hmdmem hvar houterMd hdef hhas
  | some vExpr =>
    have hupdTbl' := hupdTbl
    simp only [halloc, Bool.and_eq_true] at hupdTbl'
    rcases hupdTbl' with ⟨hne, hupdEq⟩
    obtain ⟨envPre, envUpd, k, vVal, hbounds, hpre, hvdef, hvne, hkalloc,
      henvUpd, hpost, hupdFn, htbl⟩ :=
      step_some_tbl_update m s t br vExpr hrel halloc hne hupdEq htotal
    have hcasesT := table_cases_of_allocKey m s hkalloc
    have htblT : t m.sp.tblVar = s m.sp.tblVar ∨
        ∃ (k' : Fin (sizes m.sp.gAlloc)) (vVal' : Val sizes A),
          t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k') vVal' ∧
          vVal' ≠ m.emptyV ∧
          (m.tblEntry s k' = vVal' ∨
            (m.tblEntry s k' = m.emptyV ∧
              ∀ k'' : Fin (sizes m.sp.gAlloc), m.tblEntry s k'' ≠ vVal')) :=
      Or.inr ⟨k, vVal, htbl, hvne, hcasesT⟩
    unfold checkMapWitnessStep at hcheck
    simp only [halloc] at hcheck
    cases hclass : classifyMapUpd mv outer true br.bounds (br.updates mv) with
    | none => simp [hclass] at hcheck
    | some kind =>
      cases kind with
      | unchanged =>
        have hupdExpr := classifyMapUpd_unchanged hclass
        have hupdEq' : br.updates mv = .var (.inl mv) :=
          exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hupdExpr
        exact witnessMapHas_unchanged m s t br envUpd hupdFn mv outer valPath sent
          hupdExpr htblT htotal hmap md hmdmem hvar houterMd hdef hhas
      | single0 valExpr =>
        obtain ⟨houterEq, _hallocBool, v, hshape, hv⟩ := classifyMapUpd_single0 hclass
        subst v
        simp only [hclass] at hcheck
        simp only [Bool.and_eq_true] at hcheck
        rcases hcheck with ⟨hExtract, hGuardNeq⟩
        have hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = none ∧
            md.defaultAtom = sent ∧ m.mdTotal s md :=
          ⟨md, hmdmem, hvar, houterMd.trans houterEq, hdef, hmapMdTotal⟩
        have hhasS : m.witnessMapHas s mv none valPath sent k0 := by
          simpa [houterEq] using hhas
        have hsoundS : m.witnessMapSound s mv none valPath sent := by
          simpa [houterEq] using hsound
        have hres := witnessMapHas_single0 m s t br envPre envUpd vExpr k vVal mv
          valPath sent valExpr hupdFn henvUpd hvdef hpre hpost hshape hTotal htbl
          htotal hExtract hGuardNeq hsoundS hhasS
        simpa [houterEq] using hres
      | broadcast1 gO valExpr =>
        obtain ⟨houterEq, _hallocBool, msk, v, hshape, hmask, hv⟩ :=
          classifyMapUpd_broadcast1 hclass
        subst v
        simp only [hclass] at hcheck
        simp only [Bool.and_eq_true] at hcheck
        rcases hcheck with ⟨hExtract, hGuardNeq⟩
        have houterMd' : md.outerSort = some gO := houterMd.trans houterEq
        have hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = some gO ∧
            md.defaultAtom = sent ∧ m.mdTotal s md :=
          ⟨md, hmdmem, hvar, houterMd', hdef, hmapMdTotal⟩
        have hsize := hnonempty gO houterEq
        let o0 : Fin (sizes gO) := ⟨0, hsize⟩
        have hhasS : m.witnessMapHas s mv (some gO) valPath sent k0 := by
          simpa [houterEq] using hhas
        have hres := witnessMapHas_broadcast1 m s t br envPre envUpd vExpr k vVal mv
          gO msk valPath sent valExpr hupdFn henvUpd hvdef hpre hpost hshape hmask hTotal
          htbl htotal hExtract hGuardNeq o0 hhasS
        simpa [houterEq] using hres
      | single1 idx valExpr =>
        obtain ⟨_hallocBool, gOuter, v1, idxDb, houtEq, hshape, hv1,
          hidxpos, hbound, hidxeq⟩ := classifyMapUpd_single1 hclass
        subst v1
        simp only [hclass] at hcheck
        simp only [Bool.and_eq_true] at hcheck
        rcases hcheck with ⟨hExtract, hGuardNeq⟩
        have hidxlt : idxDb - 1 < br.bounds.length := isBoundOfSort_lt hbound
        obtain ⟨o, ho⟩ := isBoundOfSort_value m s hbounds hidxlt hbound
        have hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            envUpd (.localVar idxDb) = Val.key ⟨gOuter, o⟩ := by
          simp only [evalExprRec]
          rw [henvUpd]
          have hid : idxDb = (idxDb - 1) + 1 := by omega
          rw [hid]
          simp only [push]
          exact ho
        have houterMd' : md.outerSort = some gOuter := houterMd.trans houtEq
        have hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = some gOuter ∧
            md.defaultAtom = sent ∧ m.mdTotal s md :=
          ⟨md, hmdmem, hvar, houterMd', hdef, hmapMdTotal⟩
        have hhasS : m.witnessMapHas s mv (some gOuter) valPath sent k0 := by
          simpa [houtEq] using hhas
        have hres := witnessMapHas_single1 m s t br envPre envUpd vExpr k vVal mv
          gOuter idxDb o valPath sent valExpr hupdFn henvUpd hvdef hkeyO hpre hpost
          hshape hTotal htbl htotal hExtract hGuardNeq hhasS
        simpa [houtEq] using hres


/-! ### Section 8 proofs: set witness has-preservation (unchanged sets) -/

theorem witnessSetHasFlat_unchanged_keep {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) (keyPath valPath : List Nat)
    (htval : t sv = s sv)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s)
    {k0 : Fin (sizes m.sp.gAlloc)} (hkeyNe : m.keyV k0 ≠ m.keyV k)
    (hhas : m.witnessSetHas s sv none keyPath valPath k0) :
    m.witnessSetHas t sv none keyPath valPath k0 := by
  have hnewTblOther : m.tblEntry t k0 = m.tblEntry s k0 := by
    unfold Model.tblEntry
    rw [htbl]
    simp only [Model.keyV]
    exact Val.apply_update_ne htotalTbl.1 (by simpa [Model.keyV] using hkeyNe) vVal
  unfold Model.witnessSetHas at hhas ⊢
  dsimp only at hhas ⊢
  rcases hhas with ⟨w, hw, hkey, hval⟩
  refine ⟨w, ?_, hkey, ?_⟩
  · rw [htval]
    exact hw
  · rw [hnewTblOther, hval]

theorem witnessSetHasOuter_unchanged_keep {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) {gO : Fin d} (keyPath valPath : List Nat)
    (htval : t sv = s sv)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s)
    {k0 : Fin (sizes m.sp.gAlloc)} (hkeyNe : m.keyV k0 ≠ m.keyV k)
    (hhas : m.witnessSetHas s sv (some gO) keyPath valPath k0) :
    m.witnessSetHas t sv (some gO) keyPath valPath k0 := by
  have hnewTblOther : m.tblEntry t k0 = m.tblEntry s k0 := by
    unfold Model.tblEntry
    rw [htbl]
    simp only [Model.keyV]
    exact Val.apply_update_ne htotalTbl.1 (by simpa [Model.keyV] using hkeyNe) vVal
  unfold Model.witnessSetHas at hhas ⊢
  dsimp only at hhas ⊢
  rcases hhas with ⟨o, w, hw, hkey, hval⟩
  refine ⟨o, w, ?_, hkey, ?_⟩
  · rw [htval]
    exact hw
  · rw [hnewTblOther, hval]



/-! ### Section 8 proofs: set witness source has-preservation across steps -/

theorem witnessSetHasFlat_tableUnchanged {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (sv : V) (keyPath valPath : List Nat)
    (htval : t sv = s sv) (htbl : t m.sp.tblVar = s m.sp.tblVar)
    {k0 : Fin (sizes m.sp.gAlloc)}
    (hhas : m.witnessSetHas s sv none keyPath valPath k0) :
    m.witnessSetHas t sv none keyPath valPath k0 := by
  unfold Model.witnessSetHas at hhas ⊢
  dsimp only at hhas ⊢
  rcases hhas with ⟨w, hw, hkey, hval⟩
  refine ⟨w, ?_, hkey, ?_⟩
  · rw [htval]; exact hw
  · have htE : m.tblEntry t k0 = m.tblEntry s k0 := by
      unfold Model.tblEntry; rw [htbl]
    rw [htE, hval]

theorem witnessSetHasOuter_tableUnchanged {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (sv : V) {gO : Fin d} (keyPath valPath : List Nat)
    (htval : t sv = s sv) (htbl : t m.sp.tblVar = s m.sp.tblVar)
    {k0 : Fin (sizes m.sp.gAlloc)}
    (hhas : m.witnessSetHas s sv (some gO) keyPath valPath k0) :
    m.witnessSetHas t sv (some gO) keyPath valPath k0 := by
  unfold Model.witnessSetHas at hhas ⊢
  dsimp only at hhas ⊢
  rcases hhas with ⟨o, w, hw, hkey, hval⟩
  refine ⟨o, w, ?_, hkey, ?_⟩
  · rw [htval]; exact hw
  · have htE : m.tblEntry t k0 = m.tblEntry s k0 := by
      unfold Model.tblEntry; rw [htbl]
    rw [htE, hval]

theorem witnessSetSource_stepHas_none {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (sv : V) (outer : Option (Fin d)) (keyPath valPath : List Nat)
    (hasMapWitnessForH : Bool)
    (hrel : m.StepBranchRel s t br)
    (halloc : br.allocVal = none)
    (hupdTbl : exprEqb (br.updates m.sp.tblVar) (.var (.inl m.sp.tblVar)) = true)
    (hcheck : (checkSetWitnessStep sizes br sv outer keyPath valPath hasMapWitnessForH).1 = true)
    {k0 : Fin (sizes m.sp.gAlloc)}
    (hhas : m.witnessSetHas s sv outer keyPath valPath k0) :
    m.witnessSetHas t sv outer keyPath valPath k0 := by
  obtain ⟨envPre, envUpd, hbounds, hpre, henvUpd, hpost, hupdFn, htblEq⟩ :=
    step_none_tbl_update m s t br hrel halloc hupdTbl
  simp only [halloc, checkSetWitnessStep] at hcheck
  have hupdEq' : br.updates sv = .var (.inl sv) :=
    exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hcheck
  have htval : t sv = s sv := by
    rw [hupdFn sv, hupdEq']; rfl
  cases outer with
  | none =>
    exact witnessSetHasFlat_tableUnchanged m s t sv keyPath valPath htval htblEq hhas
  | some gO =>
    exact witnessSetHasOuter_tableUnchanged m s t sv (gO := gO) keyPath valPath
      htval htblEq hhas

theorem witnessSetSource_stepHas_some {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (sv : V) (outer : Option (Fin d)) (keyPath valPath : List Nat)
    (hasMapWitnessForH : Bool)
    (vExpr : Expr d (ExtVar V consts.length))
    (halloc : br.allocVal = some vExpr)
    (envPre envUpd : Env sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (hbounds : m.EvalBounds s br.bounds emptyEnv envPre)
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hpost : evalForm m.sem.ops (m.liftS s) (m.liftS s) envUpd br.postGuard)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s) (helem : m.elemFixedHold s)
    (hcheck : (checkSetWitnessStep sizes br sv outer keyPath valPath hasMapWitnessForH).1 = true)
    (hef : ∃ ef ∈ m.sp.elemFixedVars, ef.var = sv ∧ ef.outerSort = outer)
    (hnonempty : ∀ g : Fin d, outer = some g → 0 < sizes g)
    {k0 : Fin (sizes m.sp.gAlloc)}
    (hkeyNe : m.keyV k0 ≠ m.keyV k)
    (hhas : m.witnessSetHas s sv outer keyPath valPath k0) :
    m.witnessSetHas t sv outer keyPath valPath k0 := by
  obtain ⟨ef, hefmem, hvar, houterEf⟩ := hef
  have hhold := helem ef hefmem
  cases hout : outer with
  | none =>
    simp only [hout] at houterEf
    have houtEf : ef.outerSort = none := houterEf
    have hsetOld : Val.isSet (s sv) := by
      have ht := hhold.1
      unfold Model.efTotal at ht
      rw [houtEf] at ht
      simpa [hvar] using ht
    have hhasN : m.witnessSetHas s sv none keyPath valPath k0 := by
      simpa [hout] using hhas
    unfold checkSetWitnessStep at hcheck
    simp only [halloc] at hcheck
    cases hclass : classifySetUpd sv outer true br.bounds (br.updates sv) with
    | none => simp [hclass] at hcheck
    | some kind =>
      cases kind with
      | unchanged =>
        have hupdExpr := classifySetUpd_unchanged hclass
        have hupdEq' : br.updates sv = .var (.inl sv) :=
          exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hupdExpr
        have htval : t sv = s sv := by
          rw [hupdFn sv, hupdEq']; rfl
        exact witnessSetHasFlat_unchanged_keep m s t k vVal sv keyPath valPath htval
          htbl htotalTbl hkeyNe hhasN
      | add0 elemExpr =>
        obtain ⟨houter0, v, hshape, hv⟩ := classifySetUpd_add0 hclass
        subst v
        simp only [hclass] at hcheck
        simp only [Bool.and_eq_true] at hcheck
        rcases hcheck with ⟨hExtractKey, hExtractVal⟩
        exact witnessSetHas_add0 m s t br envPre envUpd vExpr k vVal sv
          keyPath valPath elemExpr hupdFn henvUpd hvdef hshape htbl htotalTbl
          hsetOld hExtractKey hExtractVal hhasN
      | rem0 elemExpr =>
        obtain ⟨houter0, v, hshape, hv⟩ := classifySetUpd_rem0 hclass
        subst v
        simp only [hclass] at hcheck
        simp only [Bool.and_eq_true] at hcheck
        rcases hcheck with ⟨_hMapW, hFP⟩
        have heq := formProvesEq_applyPath_key m s s envUpd elemExpr keyPath 0 hpost hFP
        have hlocal : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            envUpd (.localVar 0) = m.keyV k := by
          simp only [evalExprRec]
          rw [henvUpd]
          rfl
        rw [hlocal] at heq
        have hElemKey : applyPathVal m.sem.ops
            (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
              envUpd elemExpr) keyPath = m.keyV k := by
          simpa [evalExpr] using heq
        exact witnessSetHas_rem0_keep m s t br envUpd k vVal sv keyPath valPath
          elemExpr hupdFn hshape htbl htotalTbl hkeyNe hElemKey hhasN
      | broadcastAdd1 gOuter elemExpr =>
        obtain ⟨houterS, msk, v, hshape, hmask, hv⟩ :=
          classifySetUpd_broadcastAdd1 hclass
        subst v
        rw [hout] at houterS
        simp at houterS
      | singleAdd1 idx elemExpr =>
        obtain ⟨gOuter, v1, idxDb, houterS, hshape, hv1, hidxcond, hbound, hidxeq⟩ :=
          classifySetUpd_singleAdd1 hclass
        subst v1
        rw [hout] at houterS
        simp at houterS
      | singleRem1 idx elemExpr =>
        obtain ⟨gOuter, v1, idxDb, houterS, hshape, hv1, hidxcond, hbound, hidxeq⟩ :=
          classifySetUpd_singleRem1 hclass
        subst v1
        rw [hout] at houterS
        simp at houterS
  | some gO =>
    simp only [hout] at houterEf
    have houtEf : ef.outerSort = some gO := houterEf
    have htotEf := hhold.1
    unfold Model.efTotal at htotEf
    rw [houtEf] at htotEf
    have hinnerSet : ∀ o : Fin (sizes gO),
        Val.isSet (Val.apply (s sv) (Val.key ⟨gO, o⟩)) := by
      intro o
      simpa [hvar] using htotEf.2.2 o
    have hhasO : m.witnessSetHas s sv (some gO) keyPath valPath k0 := by
      simpa [hout] using hhas
    unfold checkSetWitnessStep at hcheck
    simp only [halloc] at hcheck
    cases hclass : classifySetUpd sv outer true br.bounds (br.updates sv) with
    | none => simp [hclass] at hcheck
    | some kind =>
      cases kind with
      | unchanged =>
        have hupdExpr := classifySetUpd_unchanged hclass
        have hupdEq' : br.updates sv = .var (.inl sv) :=
          exprEqb_ext_sound (fun {a b} h => beq_iff_eq.mp h) hupdExpr
        have htval : t sv = s sv := by
          rw [hupdFn sv, hupdEq']; rfl
        exact witnessSetHasOuter_unchanged_keep m s t k vVal sv (gO := gO)
          keyPath valPath htval htbl htotalTbl hkeyNe hhasO
      | add0 elemExpr =>
        obtain ⟨houter0, v, hshape, hv⟩ := classifySetUpd_add0 hclass
        subst v
        rw [hout] at houter0
        simp at houter0
      | rem0 elemExpr =>
        obtain ⟨houter0, v, hshape, hv⟩ := classifySetUpd_rem0 hclass
        subst v
        rw [hout] at houter0
        simp at houter0
      | broadcastAdd1 gOuter elemExpr =>
        obtain ⟨houterS, msk, v, hshape, hmask, hv⟩ :=
          classifySetUpd_broadcastAdd1 hclass
        subst v
        rw [hout] at houterS
        injection houterS with hgEq
        subst hgEq
        simp only [hclass] at hcheck
        simp only [Bool.and_eq_true] at hcheck
        rcases hcheck with ⟨hExtractKey, hExtractVal⟩
        have hmaskEq := maskEqb_sound hmask
        have hsize := hnonempty gO hout
        let o0 : Fin (sizes gO) := ⟨0, hsize⟩
        exact witnessSetHasOuter_broadcastAdd1 m s t br envPre envUpd vExpr k
          vVal sv gO msk o0 keyPath valPath elemExpr hupdFn henvUpd hvdef hshape
          hmaskEq htbl htotalTbl hinnerSet hExtractKey hExtractVal hhasO
      | singleAdd1 idx elemExpr =>
        obtain ⟨gOuter, v1, idxDb, houterS, hshape, hv1, hidxcond, hbound, hidxeq⟩ :=
          classifySetUpd_singleAdd1 hclass
        subst v1
        rw [hout] at houterS
        injection houterS with hgEq
        subst hgEq
        simp only [hclass] at hcheck
        simp only [Bool.and_eq_true] at hcheck
        rcases hcheck with ⟨hExtractKey, hExtractVal⟩
        have hidxcond0 : 1 ≤ idxDb := by simpa using hidxcond
        have hbound0 : isBoundOfSort br.bounds gO (idxDb - 1) = true := by
          simpa using hbound
        have hidxlt : idxDb - 1 < br.bounds.length := isBoundOfSort_lt hbound0
        obtain ⟨o, ho⟩ := isBoundOfSort_value m s hbounds hidxlt hbound0
        have hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            envUpd (.localVar idxDb) = Val.key ⟨gO, o⟩ := by
          simp only [evalExprRec]
          rw [henvUpd]
          have hid : idxDb = (idxDb - 1) + 1 := by omega
          rw [hid]
          simp only [push]
          exact ho
        have hTotal : ∃ md ∈ m.sp.elemFixedVars, md.var = sv ∧ md.outerSort = some gO ∧
            m.efTotal s md := ⟨ef, hefmem, hvar, houtEf, hhold.1⟩
        exact witnessSetHasOuter_singleAdd1 m s t br envPre envUpd vExpr k vVal
          sv gO idxDb o keyPath valPath elemExpr hupdFn henvUpd hvdef hkeyO
          hshape hTotal htbl htotalTbl hExtractKey hExtractVal hhasO
      | singleRem1 idx elemExpr =>
        obtain ⟨gOuter, v1, idxDb, houterS, hshape, hv1, hidxcond, hbound, hidxeq⟩ :=
          classifySetUpd_singleRem1 hclass
        subst v1
        rw [hout] at houterS
        injection houterS with hgEq
        subst hgEq
        simp only [hclass] at hcheck
        simp only [Bool.and_eq_true] at hcheck
        rcases hcheck with ⟨_hMapW, hFP⟩
        have hidxcond0 : 1 ≤ idxDb := by simpa using hidxcond
        have hbound0 : isBoundOfSort br.bounds gO (idxDb - 1) = true := by
          simpa using hbound
        have hidxlt : idxDb - 1 < br.bounds.length := isBoundOfSort_lt hbound0
        obtain ⟨o, ho⟩ := isBoundOfSort_value m s hbounds hidxlt hbound0
        have hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            envUpd (.localVar idxDb) = Val.key ⟨gO, o⟩ := by
          simp only [evalExprRec]
          rw [henvUpd]
          have hid : idxDb = (idxDb - 1) + 1 := by omega
          rw [hid]
          simp only [push]
          exact ho
        let envPush := push envUpd (Val.apply (s sv) (Val.key ⟨gO, o⟩))
        have hformPush : evalForm m.sem.ops (m.liftS s) (m.liftS s)
            envPush (shiftForm 1 br.postGuard) := by
          rw [eval_shiftForm_push1]
          exact hpost
        have heq := formProvesEq_applyPath_key m s s envPush elemExpr keyPath 1 hformPush hFP
        have hlocal : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            envPush (.localVar 1) = m.keyV k := by
          simp only [envPush, push, evalExprRec]
          rw [henvUpd]
          rfl
        rw [hlocal] at heq
        have hElemKey : applyPathVal m.sem.ops
            (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
              (push envUpd (Val.apply (s sv) (Val.key ⟨gO, o⟩))) elemExpr)
            keyPath = m.keyV k := by
          simpa [envPush, evalExpr] using heq
        have hTotal : ∃ md ∈ m.sp.elemFixedVars, md.var = sv ∧ md.outerSort = some gO ∧
            m.efTotal s md := ⟨ef, hefmem, hvar, houtEf, hhold.1⟩
        exact witnessSetHasOuter_singleRem1_keep m s t br envUpd k vVal sv gO
          idxDb o keyPath valPath elemExpr hupdFn hkeyO hshape hTotal htbl
          htotalTbl hkeyNe hElemKey hhasO


/-! ### Section 8 proofs: fresh-key map witness construction (single0) -/

theorem witnessMapHas_flat_of_entry {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s : State V sizes A)
    (mv : V) (valPath : List Nat) (sent : Nat)
    (k : Fin (sizes m.sp.gAlloc)) (val : Val sizes A)
    (hmapEntry : m.mapEntryFlat s mv k = val)
    (hne : val ≠ Val.atom (m.sem.ops.atomVal sent))
    (happly : applyPathVal m.sem.ops val valPath = m.tblEntry s k) :
    m.witnessMapHas s mv none valPath sent k := by
  unfold Model.witnessMapHas
  dsimp only
  rw [hmapEntry]
  exact ⟨hne, happly⟩

theorem witnessMapHas_outer_of_entry {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s : State V sizes A)
    (mv : V) (gO : Fin d) (o : Fin (sizes gO)) (valPath : List Nat) (sent : Nat)
    (k : Fin (sizes m.sp.gAlloc)) (val : Val sizes A)
    (hmapEntry : m.mapEntryOuter s mv (gO := gO) o k = val)
    (hne : val ≠ Val.atom (m.sem.ops.atomVal sent))
    (happly : applyPathVal m.sem.ops val valPath = m.tblEntry s k) :
    m.witnessMapHas s mv (some gO) valPath sent k := by
  unfold Model.witnessMapHas
  dsimp only
  refine ⟨o, ?_, ?_⟩
  · rw [hmapEntry]; exact hne
  · rw [hmapEntry]; exact happly

theorem mapFresh_single0 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (mv : V) (valPath : List Nat) (sent : Nat)
    (valExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hpre : evalForm m.sem.ops (m.liftS s) (m.liftS s) envPre br.preGuard)
    (hpost : evalForm m.sem.ops (m.liftS s) (m.liftS s) envUpd br.postGuard)
    (hupdShape : br.updates mv =
      .except (.var (.inl mv)) (.localVar 0) valExpr)
    (hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = none ∧
      md.defaultAtom = sent ∧ m.mdTotal s md)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s)
    (hExtract : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      valExpr valPath (shiftExpr 2 vExpr) = true)
    (hGuardNeq : @exprNeqAtom d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      sent (.conj (shiftForm 2 br.preGuard) (shiftForm 1 br.postGuard)) valExpr = true) :
    m.witnessMapHas t mv none valPath sent k := by
  obtain ⟨md, hmdmem, hvar, houterMd, hdef, hmdTotal⟩ := hTotal
  have htotOld := hmdTotal
  unfold Model.mdTotal at htotOld
  rw [houterMd] at htotOld
  have hsvMapV : Val.isSingleValuedFn (s mv) := by
    simpa [hvar] using htotOld.1
  have hdomMapV : Val.domain (s mv) = Val.groupSet (singleMask m.sp.gAlloc) := by
    simpa [hvar] using htotOld.2
  have hmemK : Val.mem (m.keyV k) (Val.domain (s mv)) := by
    rw [hdomMapV]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
      ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩
  have hmapsK : Val.mapsTo (s mv) (m.keyV k) (Val.apply (s mv) (m.keyV k)) :=
    Val.mapsTo_of_mem_domain hsvMapV hmemK
  have hlkK := Val.fnLookup_unique hmapsK (fun w hw => hsvMapV.2 _ _ _ hw hmapsK)
  let oldVal := Val.apply (s mv) (m.keyV k)
  let envRHS := push envUpd oldVal
  let val := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err) envRHS valExpr
  have hbase : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.var (.inl mv)) = s mv := by rfl
  have hkey : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.localVar 0) = m.keyV k := by
    rw [henvUpd]; rfl
  have houterEval := eval_except_val m.sem.ops (m.liftS s) (m.liftS s) envUpd
    (.var (.inl mv)) (.localVar 0) valExpr hbase hkey hsvMapV.1 hlkK rfl
  have htval : t mv = Val.update (s mv) (m.keyV k) val := by
    rw [hupdFn mv, hupdShape, houterEval]
    simp only [hsvMapV.1, hlkK, ↓reduceIte]
    rfl
  have hmapEntry : m.mapEntryFlat t mv k = val := by
    unfold Model.mapEntryFlat
    rw [htval]
    have hup := Val.apply_update_eq hsvMapV hmemK val
    simpa [Model.keyV] using hup
  have hvalNe : val ≠ Val.atom (m.sem.ops.atomVal sent) := by
    have hform : evalForm m.sem.ops (m.liftS s) (m.liftS s) envRHS
        (.conj (shiftForm 2 br.preGuard) (shiftForm 1 br.postGuard)) := by
      change evalForm m.sem.ops (m.liftS s) (m.liftS s) envRHS (shiftForm 2 br.preGuard) ∧
        evalForm m.sem.ops (m.liftS s) (m.liftS s) envRHS (shiftForm 1 br.postGuard)
      refine ⟨?_, ?_⟩
      · have heq : envRHS = push (push envPre (m.keyV k)) oldVal := by
          simp only [envRHS, henvUpd]
        rw [heq, eval_shiftForm_push2]
        exact hpre
      · rw [eval_shiftForm_push1]
        exact hpost
    have := exprNeqAtom_sound_ext m.sem (m.liftS s) (m.liftS s) envRHS sent
      (.conj (shiftForm 2 br.preGuard) (shiftForm 1 br.postGuard)) hform hGuardNeq
    simpa [val, evalExpr] using this
  have happly : applyPathVal m.sem.ops val valPath = m.tblEntry t k := by
    have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envRHS
      valPath valExpr (shiftExpr 2 vExpr) hExtract
    have hshift : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envRHS
        (shiftExpr 2 vExpr) = vVal := by
      rw [hvdef]
      have h := eval_shiftExpr_push2 m.sem.ops (m.liftS s) (m.liftS s) envPre
        (m.keyV k) oldVal vExpr
      have heR : envRHS = push (push envPre (m.keyV k)) oldVal := by
        simp only [envRHS, henvUpd]
      rw [heR]; exact h
    rw [hshift] at he
    have hnewTbl : m.tblEntry t k = vVal := by
      unfold Model.tblEntry
      rw [htbl]
      have hmemKtbl : Val.mem (m.keyV k) (Val.domain (s m.sp.tblVar)) := by
        rw [htotalTbl.2]
        exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
          ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩
      have hup := Val.apply_update_eq htotalTbl.1 hmemKtbl vVal
      simpa [Model.keyV] using hup
    rw [hnewTbl]
    simpa [val, evalExpr] using he
  exact witnessMapHas_flat_of_entry m t mv valPath sent k val hmapEntry hvalNe happly



/-! ### Section 8 proofs: fresh-key map witness construction (broadcast1) -/

theorem mapFresh_broadcast1 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (mv : V) (gO : Fin d) (msk : GroupMask d) (o0 : Fin (sizes gO))
    (valPath : List Nat) (sent : Nat)
    (valExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hpre : evalForm m.sem.ops (m.liftS s) (m.liftS s) envPre br.preGuard)
    (hpost : evalForm m.sem.ops (m.liftS s) (m.liftS s) envUpd br.postGuard)
    (hupdShape : br.updates mv =
      .fnConstruct (.groupSet msk)
        (.except (.fnApp (.var (.inl mv)) (.localVar 0)) (.localVar 1) valExpr))
    (hmask : maskEqb msk (singleMask gO) = true)
    (hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = some gO ∧
      md.defaultAtom = sent ∧ m.mdTotal s md)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s)
    (hExtract : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      valExpr valPath (shiftExpr 3 vExpr) = true)
    (hGuardNeq : @exprNeqAtom d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      sent (.conj (shiftForm 3 br.preGuard) (shiftForm 2 br.postGuard)) valExpr = true) :
    m.witnessMapHas t mv (some gO) valPath sent k := by
  obtain ⟨md, hmdmem, hvar, houterMd, hdef, hmdTotal⟩ := hTotal
  have hmaskEq := maskEqb_sound hmask
  have htotOld := hmdTotal
  unfold Model.mdTotal at htotOld
  rw [houterMd] at htotOld
  have hinnerV : ∀ o : Fin (sizes gO),
      Val.isSingleValuedFn (Val.apply (s mv) (Val.key ⟨gO, o⟩)) ∧
      Val.domain (Val.apply (s mv) (Val.key ⟨gO, o⟩)) =
        Val.groupSet (singleMask m.sp.gAlloc) := by
    intro o
    simpa [hvar] using htotOld.2.2 o
  have hmemK : ∀ o : Fin (sizes gO),
      Val.mem (m.keyV k) (Val.domain (Val.apply (s mv) (Val.key ⟨gO, o⟩))) := by
    intro o
    rw [(hinnerV o).2]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
      ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩
  have hbody : ∀ o : Fin (sizes gO),
      evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.key ⟨gO, o⟩))
        (.except (.fnApp (.var (.inl mv)) (.localVar 0)) (.localVar 1) valExpr) =
        Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
          (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push (push envUpd (Val.key ⟨gO, o⟩))
              (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr) := by
    intro o
    have hbase : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.key ⟨gO, o⟩))
        (.fnApp (.var (.inl mv)) (.localVar 0)) =
        Val.apply (s mv) (Val.key ⟨gO, o⟩) := rfl
    have hkey : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.key ⟨gO, o⟩)) (.localVar 1) = m.keyV k := by
      simp only [evalExprRec, push]
      rw [henvUpd]; rfl
    have hsvInner := (hinnerV o).1
    have hmapsK : Val.mapsTo (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
        (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) :=
      Val.mapsTo_of_mem_domain hsvInner (hmemK o)
    have hlkK := Val.fnLookup_unique hmapsK (fun w hw => hsvInner.2 _ _ _ hw hmapsK)
    have hex := eval_except_val m.sem.ops (m.liftS s) (m.liftS s)
      (push envUpd (Val.key ⟨gO, o⟩))
      (.fnApp (.var (.inl mv)) (.localVar 0)) (.localVar 1) valExpr
      hbase hkey hsvInner.1 hlkK rfl
    simp only [hsvInner.1, hlkK, ↓reduceIte] at hex
    simpa [evalExpr] using hex
  have htval : t mv = Val.fnConstruct (Val.groupSet (singleMask gO))
      (fun w => evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd w)
        (.except (.fnApp (.var (.inl mv)) (.localVar 0)) (.localVar 1) valExpr)) := by
    rw [hupdFn mv, hupdShape, hmaskEq, evalExpr_fnConstruct_step, evalExpr_groupSet']
  have happlyOuter : ∀ o : Fin (sizes gO),
      Val.apply (t mv) (Val.key ⟨gO, o⟩) =
        Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
          (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push (push envUpd (Val.key ⟨gO, o⟩))
              (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr) := by
    intro o
    rw [htval, val_fnConstruct_groupSet_apply_gen gO _ o]
    exact hbody o
  have hmemKtbl : ∀ k' : Fin (sizes m.sp.gAlloc),
      Val.mem (m.keyV k') (Val.domain (s m.sp.tblVar)) := by
    intro k'
    rw [htotalTbl.2]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k')).mpr
      ⟨⟨m.sp.gAlloc, k'⟩, by simp [singleMask], rfl⟩
  have hnewTbl : m.tblEntry t k = vVal := by
    unfold Model.tblEntry
    rw [htbl]
    simpa [Model.keyV] using Val.apply_update_eq htotalTbl.1 (hmemKtbl k) vVal
  let envDeep := push (push envUpd (Val.key ⟨gO, o0⟩))
    (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k))
  let val := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
    envDeep valExpr
  have hmapEntry : m.mapEntryOuter t mv (gO := gO) o0 k = val := by
    unfold Model.mapEntryOuter
    rw [happlyOuter o0]
    have hsv := (hinnerV o0).1
    have hup := Val.apply_update_eq hsv (hmemK o0)
      (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push (push envUpd (Val.key ⟨gO, o0⟩))
          (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k))) valExpr)
    simpa [Model.keyV, envDeep, val] using hup
  have hne : val ≠ Val.atom (m.sem.ops.atomVal sent) := by
    have hform : evalForm m.sem.ops (m.liftS s) (m.liftS s) envDeep
        (.conj (shiftForm 3 br.preGuard) (shiftForm 2 br.postGuard)) := by
      change evalForm m.sem.ops (m.liftS s) (m.liftS s) envDeep (shiftForm 3 br.preGuard) ∧
        evalForm m.sem.ops (m.liftS s) (m.liftS s) envDeep (shiftForm 2 br.postGuard)
      refine ⟨?_, ?_⟩
      · simp only [envDeep, henvUpd]
        rw [eval_shiftForm_push3]
        exact hpre
      · rw [eval_shiftForm_push2]
        exact hpost
    have := exprNeqAtom_sound_ext m.sem (m.liftS s) (m.liftS s) envDeep
      sent (.conj (shiftForm 3 br.preGuard) (shiftForm 2 br.postGuard)) hform hGuardNeq
    simpa [val, evalExpr] using this
  have happly : applyPathVal m.sem.ops val valPath = m.tblEntry t k := by
    have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envDeep
      valPath valExpr (shiftExpr 3 vExpr) hExtract
    have hshift : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envDeep
        (shiftExpr 3 vExpr) = vVal := by
      rw [hvdef]
      have h := eval_shiftExpr_push3 m.sem.ops (m.liftS s) (m.liftS s) envPre
        (m.keyV k) (Val.key ⟨gO, o0⟩)
        (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k)) vExpr
      have heq : envDeep = push (push (push envPre (m.keyV k)) (Val.key ⟨gO, o0⟩))
          (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o0⟩)) (m.keyV k)) := by
        simp only [envDeep, henvUpd]
      rw [heq]; exact h
    rw [hshift] at he
    rw [hnewTbl]
    simpa [val, evalExpr] using he
  exact witnessMapHas_outer_of_entry m t mv gO o0 valPath sent k val hmapEntry hne happly



/-! ### Section 8 proofs: fresh-key map witness construction (single1) -/

theorem mapFresh_single1 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (mv : V) (gO : Fin d) (idxDb : Nat) (o : Fin (sizes gO))
    (valPath : List Nat) (sent : Nat)
    (valExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.localVar idxDb) = Val.key ⟨gO, o⟩)
    (hpre : evalForm m.sem.ops (m.liftS s) (m.liftS s) envPre br.preGuard)
    (hpost : evalForm m.sem.ops (m.liftS s) (m.liftS s) envUpd br.postGuard)
    (hupdShape : br.updates mv =
      .except (.var (.inl mv)) (.localVar idxDb)
        (.except (.localVar 0) (.localVar 1) valExpr))
    (hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = some gO ∧
      md.defaultAtom = sent ∧ m.mdTotal s md)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s)
    (hExtract : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      valExpr valPath (shiftExpr 3 vExpr) = true)
    (hGuardNeq : @exprNeqAtom d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      sent (.conj (shiftForm 3 br.preGuard) (shiftForm 2 br.postGuard)) valExpr = true) :
    m.witnessMapHas t mv (some gO) valPath sent k := by
  obtain ⟨md, hmdmem, hvar, houterMd, hdef, hmdTotal⟩ := hTotal
  have htotOld := hmdTotal
  unfold Model.mdTotal at htotOld
  rw [houterMd] at htotOld
  have hsvOuterV : Val.isSingleValuedFn (s mv) := by
    simpa [hvar] using htotOld.1
  have hdomOuter : Val.domain (s mv) = Val.groupSet (singleMask gO) := by
    simpa [hvar] using htotOld.2.1
  have hinnerO : Val.isSingleValuedFn (Val.apply (s mv) (Val.key ⟨gO, o⟩)) := by
    simpa [hvar] using htotOld.2.2 o |>.1
  have hdomInnerO : Val.domain (Val.apply (s mv) (Val.key ⟨gO, o⟩)) =
      Val.groupSet (singleMask m.sp.gAlloc) := by
    simpa [hvar] using htotOld.2.2 o |>.2
  have hmemOuterO : Val.mem (Val.key ⟨gO, o⟩) (Val.domain (s mv)) := by
    rw [hdomOuter]
    exact (Val.mem_groupSet_iff (singleMask gO) (Val.key ⟨gO, o⟩)).mpr
      ⟨⟨gO, o⟩, by simp [singleMask], rfl⟩
  have hmapsO : Val.mapsTo (s mv) (Val.key ⟨gO, o⟩)
      (Val.apply (s mv) (Val.key ⟨gO, o⟩)) :=
    Val.mapsTo_of_mem_domain hsvOuterV hmemOuterO
  have hlkO := Val.fnLookup_unique hmapsO (fun w hw => hsvOuterV.2 _ _ _ hw hmapsO)
  have hmemK0 : Val.mem (m.keyV k) (Val.domain (Val.apply (s mv) (Val.key ⟨gO, o⟩))) := by
    rw [hdomInnerO]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
      ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩
  have hmapsK0 : Val.mapsTo (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
      (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) :=
    Val.mapsTo_of_mem_domain hinnerO hmemK0
  have hlkK := Val.fnLookup_unique hmapsK0 (fun w hw => hinnerO.2 _ _ _ hw hmapsK0)
  have hinnerEval : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
      (.except (.localVar 0) (.localVar 1) valExpr) =
      Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
        (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr) := by
    have hbase : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩))) (.localVar 0) =
        Val.apply (s mv) (Val.key ⟨gO, o⟩) := rfl
    have hkey : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩))) (.localVar 1) = m.keyV k := by
      simp only [evalExprRec, push]
      rw [henvUpd]; rfl
    have hex := eval_except_val m.sem.ops (m.liftS s) (m.liftS s)
      (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
      (.localVar 0) (.localVar 1) valExpr hbase hkey hinnerO.1 hlkK rfl
    simp only [hinnerO.1, hlkK, ↓reduceIte] at hex
    simpa [evalExpr] using hex
  let innerNew := Val.update (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)
    (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
        (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr)
  have houterEval := eval_except_val m.sem.ops (m.liftS s) (m.liftS s) envUpd
    (.var (.inl mv)) (.localVar idxDb)
    (.except (.localVar 0) (.localVar 1) valExpr)
    (bv := s mv) (kv := Val.key (A := A) ⟨gO, o⟩)
    (old := Val.apply (s mv) (Val.key ⟨gO, o⟩)) (val := innerNew)
    (by rfl) hkeyO hsvOuterV.1 hlkO (by
      change evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
        (.except (.localVar 0) (.localVar 1) valExpr) = innerNew
      exact hinnerEval)
  have htval : t mv = Val.update (s mv) (Val.key ⟨gO, o⟩) innerNew := by
    rw [hupdFn mv, hupdShape, houterEval]
    simp only [hsvOuterV.1, hlkO, ↓reduceIte]
  have hmemKtbl : ∀ k' : Fin (sizes m.sp.gAlloc),
      Val.mem (m.keyV k') (Val.domain (s m.sp.tblVar)) := by
    intro k'
    rw [htotalTbl.2]
    exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k')).mpr
      ⟨⟨m.sp.gAlloc, k'⟩, by simp [singleMask], rfl⟩
  have hnewTbl : m.tblEntry t k = vVal := by
    unfold Model.tblEntry
    rw [htbl]
    simpa [Model.keyV] using Val.apply_update_eq htotalTbl.1 (hmemKtbl k) vVal
  let envDeep := push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
    (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))
  let val := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
    envDeep valExpr
  have hmapEntry : m.mapEntryOuter t mv (gO := gO) o k = val := by
    unfold Model.mapEntryOuter
    rw [htval]
    have hout := Val.apply_update_eq hsvOuterV hmemOuterO innerNew
    have hout' : Val.apply (Val.update (s mv) (Val.key ⟨gO, o⟩) innerNew)
        (Val.key ⟨gO, o⟩) = innerNew := hout
    rw [hout']
    have hup := Val.apply_update_eq hinnerO hmemK0
      (evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
          (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr)
    have hup' : Val.apply innerNew (Val.key ⟨m.sp.gAlloc, k⟩) =
        evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          (push (push envUpd (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
            (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k))) valExpr := by
      unfold innerNew
      simpa [Model.keyV] using hup
    rw [hup']
  have hne : val ≠ Val.atom (m.sem.ops.atomVal sent) := by
    have hform : evalForm m.sem.ops (m.liftS s) (m.liftS s) envDeep
        (.conj (shiftForm 3 br.preGuard) (shiftForm 2 br.postGuard)) := by
      change evalForm m.sem.ops (m.liftS s) (m.liftS s) envDeep (shiftForm 3 br.preGuard) ∧
        evalForm m.sem.ops (m.liftS s) (m.liftS s) envDeep (shiftForm 2 br.postGuard)
      refine ⟨?_, ?_⟩
      · simp only [envDeep, henvUpd]
        rw [eval_shiftForm_push3]
        exact hpre
      · rw [eval_shiftForm_push2]
        exact hpost
    have := exprNeqAtom_sound_ext m.sem (m.liftS s) (m.liftS s) envDeep
      sent (.conj (shiftForm 3 br.preGuard) (shiftForm 2 br.postGuard)) hform hGuardNeq
    simpa [val, evalExpr] using this
  have happly : applyPathVal m.sem.ops val valPath = m.tblEntry t k := by
    have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envDeep
      valPath valExpr (shiftExpr 3 vExpr) hExtract
    have hshift : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envDeep
        (shiftExpr 3 vExpr) = vVal := by
      rw [hvdef]
      have h := eval_shiftExpr_push3 m.sem.ops (m.liftS s) (m.liftS s) envPre
        (m.keyV k) (Val.apply (s mv) (Val.key ⟨gO, o⟩))
        (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) vExpr
      have heq : envDeep = push (push (push envPre (m.keyV k))
          (Val.apply (s mv) (Val.key ⟨gO, o⟩)))
          (Val.apply (Val.apply (s mv) (Val.key ⟨gO, o⟩)) (m.keyV k)) := by
        simp only [envDeep, henvUpd]
      rw [heq]; exact h
    rw [hshift] at he
    rw [hnewTbl]
    simpa [val, evalExpr] using he
  exact witnessMapHas_outer_of_entry m t mv gO o valPath sent k val hmapEntry hne happly


/-! ### Section 8 proofs: fresh-key set witness construction (add0/broadcastAdd1) -/

theorem setFresh_add0 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) (keyPath valPath : List Nat)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hupdShape : br.updates sv =
      .cup (.var (.inl sv)) (.setEnum [elemExpr]))
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s) (hsetOld : Val.isSet (s sv))
    (hExtractKey : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr keyPath (.localVar 0) = true)
    (hExtractVal : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr valPath (shiftExpr 1 vExpr) = true) :
    m.witnessSetHas t sv none keyPath valPath k := by
  let elemVal := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
    envUpd elemExpr
  have htval : t sv = Val.cup (s sv) (Val.set [elemVal]) := by
    rw [hupdFn sv, hupdShape, evalExpr_cup', evalExpr_setEnum_single']
    rfl
  have hkeyExtract : applyPathVal m.sem.ops elemVal keyPath = m.keyV k := by
    have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envUpd
      keyPath elemExpr (.localVar 0) hExtractKey
    have hk : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (.localVar 0) = m.keyV k := by
      simp only [evalExpr]
      rw [henvUpd]; rfl
    rw [hk] at he
    simpa [elemVal, evalExpr] using he
  have hvalExtract : applyPathVal m.sem.ops elemVal valPath = vVal := by
    have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envUpd
      valPath elemExpr (shiftExpr 1 vExpr) hExtractVal
    have hs : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd
        (shiftExpr 1 vExpr) = vVal := by
      rw [hvdef, henvUpd]
      exact eval_shiftExpr_push1 m.sem.ops (m.liftS s) (m.liftS s) envPre (m.keyV k) vExpr
    rw [hs] at he
    simpa [elemVal, evalExpr] using he
  have hnewTblK : m.tblEntry t k = vVal := by
    unfold Model.tblEntry
    rw [htbl]
    have hmemKtbl : Val.mem (m.keyV k) (Val.domain (s m.sp.tblVar)) := by
      rw [htotalTbl.2]
      exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
        ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩
    have hup := Val.apply_update_eq htotalTbl.1 hmemKtbl vVal
    simpa [Model.keyV] using hup
  unfold Model.witnessSetHas
  dsimp only
  refine ⟨elemVal, ?_, hkeyExtract, ?_⟩
  · rw [htval]
    exact (Val.mem_cup_iff hsetOld (Val.isSet_set _) elemVal).mpr (Or.inr
      ((Val.mem_set_iff elemVal [elemVal]).mpr (List.mem_singleton.mpr rfl)))
  · rw [hvalExtract, hnewTblK]

theorem setFresh_broadcastAdd1 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) (gO : Fin d) (msk : GroupMask d) (o0 : Fin (sizes gO))
    (keyPath valPath : List Nat)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hupdShape : br.updates sv =
      .fnConstruct (.groupSet msk)
        (.cup (.fnApp (.var (.inl sv)) (.localVar 0)) (.setEnum [elemExpr])))
    (hmaskEq : msk = singleMask gO)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s)
    (hinnerSet : ∀ o : Fin (sizes gO),
      Val.isSet (Val.apply (s sv) (Val.key ⟨gO, o⟩)))
    (hExtractKey : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr keyPath (.localVar 1) = true)
    (hExtractVal : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr valPath (shiftExpr 2 vExpr) = true) :
    m.witnessSetHas t sv (some gO) keyPath valPath k := by
  have htval : t sv = Val.fnConstruct (Val.groupSet (singleMask gO))
      (fun w => Val.cup (Val.apply (s sv) w)
        (Val.set [evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          (push envUpd w) elemExpr])) := by
    rw [hupdFn sv, hupdShape, hmaskEq]
    apply congrArg (Val.fnConstruct (Val.groupSet (singleMask gO)))
    funext w
    simp only [evalExprRec, evalExprListRec]
    rfl
  have hinnerEq : ∀ o : Fin (sizes gO),
      Val.apply (t sv) (Val.key ⟨gO, o⟩) =
        Val.cup (Val.apply (s sv) (Val.key ⟨gO, o⟩))
          (Val.set [evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            (push envUpd (Val.key ⟨gO, o⟩)) elemExpr]) := by
    intro o
    rw [htval, val_fnConstruct_groupSet_apply_gen gO _ o]
  have hnewTblK : m.tblEntry t k = vVal := by
    unfold Model.tblEntry
    rw [htbl]
    have hmemKtbl : Val.mem (m.keyV k) (Val.domain (s m.sp.tblVar)) := by
      rw [htotalTbl.2]
      exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
        ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩
    have hup := Val.apply_update_eq htotalTbl.1 hmemKtbl vVal
    simpa [Model.keyV] using hup
  let envO := push envUpd (Val.key ⟨gO, o0⟩)
  let elemVal := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
    envO elemExpr
  unfold Model.witnessSetHas
  dsimp only
  refine ⟨o0, elemVal, ?_, ?_, ?_⟩
  · rw [hinnerEq o0]
    exact (Val.mem_cup_iff (hinnerSet o0) (Val.isSet_set _) elemVal).mpr (Or.inr
      ((Val.mem_set_iff elemVal [elemVal]).mpr (List.mem_singleton.mpr rfl)))
  · have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envO
      keyPath elemExpr (.localVar 1) hExtractKey
    have hk1 : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envO (.localVar 1) = m.keyV k := by
      simp only [envO, evalExpr, evalExprRec, push]
      rw [henvUpd]; rfl
    rw [hk1] at he
    simpa [elemVal, evalExpr] using he
  · have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envO
      valPath elemExpr (shiftExpr 2 vExpr) hExtractVal
    have hs : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envO
        (shiftExpr 2 vExpr) = vVal := by
      rw [hvdef]
      have h := eval_shiftExpr_push2 m.sem.ops (m.liftS s) (m.liftS s) envPre
        (m.keyV k) (Val.key ⟨gO, o0⟩) vExpr
      have heq : envO = push (push envPre (m.keyV k)) (Val.key ⟨gO, o0⟩) := by
        simp only [envO, henvUpd]
      rw [heq]; exact h
    rw [hs] at he
    rw [hnewTblK]
    simpa [elemVal, evalExpr] using he


/-! ### Section 8 proofs: fresh-key set witness construction (singleAdd1) -/

theorem setFresh_singleAdd1 {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V) (envPre envUpd : Env sizes A)
    (vExpr : Expr d (ExtVar V consts.length))
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (sv : V) (gO : Fin d) (idxDb : Nat) (o : Fin (sizes gO))
    (keyPath valPath : List Nat)
    (elemExpr : Expr d (ExtVar V consts.length))
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      envUpd (.localVar idxDb) = Val.key ⟨gO, o⟩)
    (hupdShape : br.updates sv =
      .except (.var (.inl sv)) (.localVar idxDb)
        (.cup (.localVar 0) (.setEnum [elemExpr])))
    (hTotal : ∃ md ∈ m.sp.elemFixedVars, md.var = sv ∧ md.outerSort = some gO ∧
      m.efTotal s md)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s)
    (hExtractKey : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr keyPath (.localVar 1) = true)
    (hExtractVal : @exprExtractsTo d (ExtVar V consts.length)
      (@Sum.instBEq V (Fin consts.length) inferInstance inferInstance)
      elemExpr valPath (shiftExpr 2 vExpr) = true) :
    m.witnessSetHas t sv (some gO) keyPath valPath k := by
  obtain ⟨md, hmdmem, hvar, houterMd, hmdTotal⟩ := hTotal
  have htot := hmdTotal
  unfold Model.efTotal at htot
  rw [houterMd] at htot
  have hsvOuter : Val.isSingleValuedFn (s sv) := by simpa [hvar] using htot.1
  have hdomOuter : Val.domain (s sv) = Val.groupSet (singleMask gO) := by
    simpa [hvar] using htot.2.1
  have hinnerSet : ∀ o' : Fin (sizes gO),
      Val.isSet (Val.apply (s sv) (Val.key ⟨gO, o'⟩)) := by
    intro o'
    simpa [hvar] using htot.2.2 o'
  have hmemOuterO : Val.mem (Val.key ⟨gO, o⟩) (Val.domain (s sv)) := by
    rw [hdomOuter]
    exact (Val.mem_groupSet_iff (singleMask gO) (Val.key ⟨gO, o⟩)).mpr
      ⟨⟨gO, o⟩, by simp [singleMask], rfl⟩
  have hmapsO : Val.mapsTo (s sv) (Val.key ⟨gO, o⟩)
      (Val.apply (s sv) (Val.key ⟨gO, o⟩)) :=
    Val.mapsTo_of_mem_domain hsvOuter hmemOuterO
  have hlkO := Val.fnLookup_unique hmapsO (fun w hw => hsvOuter.2 _ _ _ hw hmapsO)
  let envPush := push envUpd (Val.apply (s sv) (Val.key ⟨gO, o⟩))
  let elemVal := evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
    envPush elemExpr
  have hinnerEval : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
      (push envUpd (Val.apply (s sv) (Val.key ⟨gO, o⟩)))
      (.cup (.localVar 0) (.setEnum [elemExpr])) =
      Val.cup (Val.apply (s sv) (Val.key ⟨gO, o⟩)) (Val.set [elemVal]) := by
    rfl
  have houterEval := eval_except_val m.sem.ops (m.liftS s) (m.liftS s) envUpd
    (.var (.inl sv)) (.localVar idxDb)
    (.cup (.localVar 0) (.setEnum [elemExpr]))
    (bv := s sv) (kv := Val.key (A := A) ⟨gO, o⟩)
    (old := Val.apply (s sv) (Val.key ⟨gO, o⟩))
    (val := Val.cup (Val.apply (s sv) (Val.key ⟨gO, o⟩)) (Val.set [elemVal]))
    (by rfl) hkeyO hsvOuter.1 hlkO (by
      change evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
        (push envUpd (Val.apply (s sv) (Val.key ⟨gO, o⟩)))
        (.cup (.localVar 0) (.setEnum [elemExpr])) = _
      exact hinnerEval)
  have htval : t sv = Val.update (s sv) (Val.key ⟨gO, o⟩)
      (Val.cup (Val.apply (s sv) (Val.key ⟨gO, o⟩)) (Val.set [elemVal])) := by
    rw [hupdFn sv, hupdShape, houterEval]
    simp only [hsvOuter.1, hlkO, ↓reduceIte]
  have houtNew : Val.apply (t sv) (Val.key ⟨gO, o⟩) =
      Val.cup (Val.apply (s sv) (Val.key ⟨gO, o⟩)) (Val.set [elemVal]) := by
    rw [htval]
    exact Val.apply_update_eq hsvOuter hmemOuterO _
  have hnewTblK : m.tblEntry t k = vVal := by
    unfold Model.tblEntry
    rw [htbl]
    have hmemKtbl : Val.mem (m.keyV k) (Val.domain (s m.sp.tblVar)) := by
      rw [htotalTbl.2]
      exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
        ⟨⟨m.sp.gAlloc, k⟩, by simp [singleMask], rfl⟩
    have hup := Val.apply_update_eq htotalTbl.1 hmemKtbl vVal
    simpa [Model.keyV] using hup
  unfold Model.witnessSetHas
  dsimp only
  refine ⟨o, elemVal, ?_, ?_, ?_⟩
  · rw [houtNew]
    exact (Val.mem_cup_iff (hinnerSet o) (Val.isSet_set _) elemVal).mpr (Or.inr
      ((Val.mem_set_iff elemVal [elemVal]).mpr (List.mem_singleton.mpr rfl)))
  · have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envPush
      keyPath elemExpr (.localVar 1) hExtractKey
    have hk1 : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPush (.localVar 1) = m.keyV k := by
      simp only [envPush, push, evalExpr, evalExprRec]
      rw [henvUpd]; rfl
    rw [hk1] at he
    simpa [elemVal, evalExpr] using he
  · have he := exprExtractsTo_sound_ext m.sem (m.liftS s) (m.liftS s) envPush
      valPath elemExpr (shiftExpr 2 vExpr) hExtractVal
    have hs : evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPush
        (shiftExpr 2 vExpr) = vVal := by
      rw [hvdef]
      have h := eval_shiftExpr_push2 m.sem.ops (m.liftS s) (m.liftS s) envPre
        (m.keyV k) (Val.apply (s sv) (Val.key ⟨gO, o⟩)) vExpr
      have heq : envPush = push (push envPre (m.keyV k))
          (Val.apply (s sv) (Val.key ⟨gO, o⟩)) := by
        simp only [envPush, henvUpd]
      rw [heq]; exact h
    rw [hs] at he
    rw [hnewTblK]
    simpa [elemVal, evalExpr] using he


/-! ### Section 8 proofs: step_witnessSound assembly -/

theorem step_witnessSound {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (hasMapWitnessForH : Bool)
    (hrel : m.StepBranchRel s t br)
    (hupdTbl : (match br.allocVal with
      | none => exprEqb (br.updates m.sp.tblVar) (.var (.inl m.sp.tblVar))
      | some vExpr => exprNeqAtom m.sp.emptyAtom br.preGuard vExpr &&
          exprEqb (br.updates m.sp.tblVar)
            (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr))) = true)
    (htotal : m.tblTotal s) (hmap : m.mapDefaultsHold s) (helem : m.elemFixedHold s)
    (hmapAll : ∀ (v : V) (outer : Option (Fin d)) (vp : List Nat) (sent : Nat),
      WitnessSource.mapSource v outer vp sent ∈ m.sp.witnessSources →
      (checkMapWitnessStep sizes br v outer vp sent).1 = true)
    (hsetAll : ∀ (v : V) (outer : Option (Fin d)) (kp vp : List Nat),
      WitnessSource.setSource v outer kp vp ∈ m.sp.witnessSources →
      (checkSetWitnessStep sizes br v outer kp vp hasMapWitnessForH).1 = true)
    (hmapValid : ∀ (v : V) (outer : Option (Fin d)) (vp : List Nat) (sent : Nat),
      WitnessSource.mapSource v outer vp sent ∈ m.sp.witnessSources →
      ∃ md ∈ m.sp.mapDefaults, md.var = v ∧ md.outerSort = outer ∧
        md.defaultAtom = sent)
    (hsetValid : ∀ (v : V) (outer : Option (Fin d)) (kp vp : List Nat),
      WitnessSource.setSource v outer kp vp ∈ m.sp.witnessSources →
      ∃ ef ∈ m.sp.elemFixedVars, ef.var = v ∧ ef.outerSort = outer)
    (hsoundOld : m.witnessSound s) :
    m.witnessSound t := by
  intro ws hws
  cases ws with
  | mapSource v outer vp sent =>
    rcases hmapValid v outer vp sent hws with ⟨md, hmdmem, hvar, houterMd, hdef⟩
    exact mapSource_stepSound m s t br v outer vp sent hrel hupdTbl htotal hmap
      (hmapAll v outer vp sent hws) ⟨md, hmdmem, hvar, houterMd, hdef⟩
      (hsoundOld (WitnessSource.mapSource v outer vp sent) hws)
  | setSource v outer kp vp =>
    rcases hsetValid v outer kp vp hws with ⟨ef, hefmem, hvar, houterEf⟩
    have hsoundAt : m.witnessSetSoundAt s v outer kp vp := by
      simpa [Model.witnessSetSoundAt, Model.witnessSound] using
        hsoundOld (WitnessSource.setSource v outer kp vp) hws
    have hres := witnessSetSource_stepSound m s t br v outer kp vp hasMapWitnessForH
      hrel hupdTbl htotal helem (hsetAll v outer kp vp hws)
      ⟨ef, hefmem, hvar, houterEf⟩ hsoundAt
    simpa [Model.witnessSetSoundAt, Model.witnessSound] using hres


/-! ### Section 8 proofs: fresh-key source witness dispatchers -/
theorem mapSource_stepHasFresh {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (mv : V) (outer : Option (Fin d)) (valPath : List Nat) (sent : Nat)
    (vExpr : Expr d (ExtVar V consts.length))
    (halloc : br.allocVal = some vExpr)
    (envPre envUpd : Env sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (hbounds : m.EvalBounds s br.bounds emptyEnv envPre)
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (hpre : evalForm m.sem.ops (m.liftS s) (m.liftS s) envPre br.preGuard)
    (hpost : evalForm m.sem.ops (m.liftS s) (m.liftS s) envUpd br.postGuard)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s) (hmap : m.mapDefaultsHold s)
    (hcheckH : (checkMapWitnessStep sizes br mv outer valPath sent).2 = true)
    (hmd : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = outer ∧
      md.defaultAtom = sent)
    (hnonempty : ∀ g : Fin d, outer = some g → 0 < sizes g) :
    m.witnessMapHas t mv outer valPath sent k := by
  obtain ⟨md, hmdmem, hvar, houterMd, hdef⟩ := hmd
  have hmapMdTotal : m.mdTotal s md := (hmap md hmdmem).1
  unfold checkMapWitnessStep at hcheckH
  simp only [halloc] at hcheckH
  cases hclass : classifyMapUpd mv outer true br.bounds (br.updates mv) with
  | none => simp [hclass] at hcheckH
  | some kind =>
    cases kind with
    | unchanged =>
      simp [hclass] at hcheckH
    | single0 valExpr =>
      obtain ⟨houterEq, _hallocBool, v, hshape, hv⟩ := classifyMapUpd_single0 hclass
      subst v
      simp only [hclass] at hcheckH
      simp only [Bool.and_eq_true] at hcheckH
      rcases hcheckH with ⟨hExtract, hGuardNeq⟩
      have hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = none ∧
          md.defaultAtom = sent ∧ m.mdTotal s md :=
        ⟨md, hmdmem, hvar, houterMd.trans houterEq, hdef, hmapMdTotal⟩
      have hres := mapFresh_single0 m s t br envPre envUpd vExpr k vVal mv
        valPath sent valExpr hupdFn henvUpd hvdef hpre hpost hshape hTotal htbl
        htotalTbl hExtract hGuardNeq
      simpa [houterEq] using hres
    | broadcast1 gO valExpr =>
      obtain ⟨houterEq, _hallocBool, msk, v, hshape, hmask, hv⟩ :=
        classifyMapUpd_broadcast1 hclass
      subst v
      simp only [hclass] at hcheckH
      simp only [Bool.and_eq_true] at hcheckH
      rcases hcheckH with ⟨⟨hExtract, hGuardNeq⟩, _hsize⟩
      have houterMd' : md.outerSort = some gO := houterMd.trans houterEq
      have hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = some gO ∧
          md.defaultAtom = sent ∧ m.mdTotal s md :=
        ⟨md, hmdmem, hvar, houterMd', hdef, hmapMdTotal⟩
      have hsize := hnonempty gO houterEq
      let o0 : Fin (sizes gO) := ⟨0, hsize⟩
      have hres := mapFresh_broadcast1 m s t br envPre envUpd vExpr k vVal mv
        gO msk o0 valPath sent valExpr hupdFn henvUpd hvdef hpre hpost hshape hmask
        hTotal htbl htotalTbl hExtract hGuardNeq
      simpa [houterEq] using hres
    | single1 idx valExpr =>
      obtain ⟨_hallocBool, gOuter, v1, idxDb, houtEq, hshape, hv1,
        hidxpos, hbound, hidxeq⟩ := classifyMapUpd_single1 hclass
      subst v1
      simp only [hclass] at hcheckH
      simp only [Bool.and_eq_true] at hcheckH
      rcases hcheckH with ⟨hExtract, hGuardNeq⟩
      have hidxlt : idxDb - 1 < br.bounds.length := isBoundOfSort_lt hbound
      obtain ⟨o, ho⟩ := isBoundOfSort_value m s hbounds hidxlt hbound
      have hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
          envUpd (.localVar idxDb) = Val.key ⟨gOuter, o⟩ := by
        simp only [evalExprRec]
        rw [henvUpd]
        have hid : idxDb = (idxDb - 1) + 1 := by omega
        rw [hid]
        simp only [push]
        exact ho
      have houterMd' : md.outerSort = some gOuter := houterMd.trans houtEq
      have hTotal : ∃ md ∈ m.sp.mapDefaults, md.var = mv ∧ md.outerSort = some gOuter ∧
          md.defaultAtom = sent ∧ m.mdTotal s md :=
        ⟨md, hmdmem, hvar, houterMd', hdef, hmapMdTotal⟩
      have hres := mapFresh_single1 m s t br envPre envUpd vExpr k vVal mv
        gOuter idxDb o valPath sent valExpr hupdFn henvUpd hvdef hkeyO hpre hpost
        hshape hTotal htbl htotalTbl hExtract hGuardNeq
      simpa [houtEq] using hres

theorem setSource_stepHasFresh {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (sv : V) (outer : Option (Fin d)) (keyPath valPath : List Nat)
    (hasMapWitnessForH : Bool)
    (vExpr : Expr d (ExtVar V consts.length))
    (halloc : br.allocVal = some vExpr)
    (envPre envUpd : Env sizes A)
    (k : Fin (sizes m.sp.gAlloc)) (vVal : Val sizes A)
    (hbounds : m.EvalBounds s br.bounds emptyEnv envPre)
    (hupdFn : ∀ v : V, t v = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envUpd (br.updates v))
    (henvUpd : envUpd = push envPre (m.keyV k))
    (hvdef : vVal = evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr)
    (htbl : t m.sp.tblVar = Val.update (s m.sp.tblVar) (m.keyV k) vVal)
    (htotalTbl : m.tblTotal s) (helem : m.elemFixedHold s)
    (hcheckH : (checkSetWitnessStep sizes br sv outer keyPath valPath hasMapWitnessForH).2 = true)
    (hef : ∃ ef ∈ m.sp.elemFixedVars, ef.var = sv ∧ ef.outerSort = outer)
    (hnonempty : ∀ g : Fin d, outer = some g → 0 < sizes g) :
    m.witnessSetHas t sv outer keyPath valPath k := by
  obtain ⟨ef, hefmem, hvar, houterEf⟩ := hef
  have hhold := helem ef hefmem
  cases hout : outer with
  | none =>
    simp only [hout] at houterEf
    have houtEf : ef.outerSort = none := houterEf
    have hsetOld : Val.isSet (s sv) := by
      have ht := hhold.1
      unfold Model.efTotal at ht
      rw [houtEf] at ht
      simpa [hvar] using ht
    unfold checkSetWitnessStep at hcheckH
    simp only [halloc] at hcheckH
    cases hclass : classifySetUpd sv outer true br.bounds (br.updates sv) with
    | none => simp [hclass] at hcheckH
    | some kind =>
      cases kind with
      | unchanged => simp [hclass] at hcheckH
      | add0 elemExpr =>
        obtain ⟨houter0, v, hshape, hv⟩ := classifySetUpd_add0 hclass
        subst v
        simp only [hclass] at hcheckH
        simp only [Bool.and_eq_true] at hcheckH
        rcases hcheckH with ⟨hExtractKey, hExtractVal⟩
        exact setFresh_add0 m s t br envPre envUpd vExpr k vVal sv keyPath
          valPath elemExpr hupdFn henvUpd hvdef hshape htbl htotalTbl hsetOld
          hExtractKey hExtractVal
      | rem0 elemExpr =>
        obtain ⟨houter0, v, hshape, hv⟩ := classifySetUpd_rem0 hclass
        subst v
        simp [hclass] at hcheckH
      | broadcastAdd1 gOuter elemExpr =>
        obtain ⟨houterS, msk, v, hshape, hmask, hv⟩ :=
          classifySetUpd_broadcastAdd1 hclass
        subst v
        rw [hout] at houterS
        simp at houterS
      | singleAdd1 idx elemExpr =>
        obtain ⟨gOuter, v1, idxDb, houterS, hshape, hv1, hidxcond, hbound, hidxeq⟩ :=
          classifySetUpd_singleAdd1 hclass
        subst v1
        rw [hout] at houterS
        simp at houterS
      | singleRem1 idx elemExpr =>
        obtain ⟨gOuter, v1, idxDb, houterS, hshape, hv1, hidxcond, hbound, hidxeq⟩ :=
          classifySetUpd_singleRem1 hclass
        subst v1
        rw [hout] at houterS
        simp at houterS
  | some gO =>
    simp only [hout] at houterEf
    have houtEf : ef.outerSort = some gO := houterEf
    have htotEf := hhold.1
    unfold Model.efTotal at htotEf
    rw [houtEf] at htotEf
    have hinnerSet : ∀ o : Fin (sizes gO),
        Val.isSet (Val.apply (s sv) (Val.key ⟨gO, o⟩)) := by
      intro o
      simpa [hvar] using htotEf.2.2 o
    unfold checkSetWitnessStep at hcheckH
    simp only [halloc] at hcheckH
    cases hclass : classifySetUpd sv outer true br.bounds (br.updates sv) with
    | none => simp [hclass] at hcheckH
    | some kind =>
      cases kind with
      | unchanged => simp [hclass] at hcheckH
      | add0 elemExpr =>
        obtain ⟨houter0, v, hshape, hv⟩ := classifySetUpd_add0 hclass
        subst v
        rw [hout] at houter0
        simp at houter0
      | rem0 elemExpr =>
        obtain ⟨houter0, v, hshape, hv⟩ := classifySetUpd_rem0 hclass
        subst v
        rw [hout] at houter0
        simp at houter0
      | broadcastAdd1 gOuter elemExpr =>
        obtain ⟨houterS, msk, v, hshape, hmask, hv⟩ :=
          classifySetUpd_broadcastAdd1 hclass
        subst v
        rw [hout] at houterS
        injection houterS with hgEq
        subst hgEq
        simp only [hclass] at hcheckH
        simp only [Bool.and_eq_true] at hcheckH
        rcases hcheckH with ⟨⟨hExtractKey, hExtractVal⟩, _hsize⟩
        have hmaskEq := maskEqb_sound hmask
        have hsize := hnonempty gO hout
        let o0 : Fin (sizes gO) := ⟨0, hsize⟩
        exact setFresh_broadcastAdd1 m s t br envPre envUpd vExpr k vVal sv gO
          msk o0 keyPath valPath elemExpr hupdFn henvUpd hvdef hshape hmaskEq
          htbl htotalTbl hinnerSet hExtractKey hExtractVal
      | singleAdd1 idx elemExpr =>
        obtain ⟨gOuter, v1, idxDb, houterS, hshape, hv1, hidxcond, hbound, hidxeq⟩ :=
          classifySetUpd_singleAdd1 hclass
        subst v1
        rw [hout] at houterS
        injection houterS with hgEq
        subst hgEq
        simp only [hclass] at hcheckH
        simp only [Bool.and_eq_true] at hcheckH
        rcases hcheckH with ⟨hExtractKey, hExtractVal⟩
        have hidxcond0 : 1 ≤ idxDb := by simpa using hidxcond
        have hbound0 : isBoundOfSort br.bounds gO (idxDb - 1) = true := by
          simpa using hbound
        have hidxlt : idxDb - 1 < br.bounds.length := isBoundOfSort_lt hbound0
        obtain ⟨o, ho⟩ := isBoundOfSort_value m s hbounds hidxlt hbound0
        have hkeyO : evalExprRec m.sem.ops (m.liftS s) (m.liftS s) (fun _ => Val.err)
            envUpd (.localVar idxDb) = Val.key ⟨gO, o⟩ := by
          simp only [evalExprRec]
          rw [henvUpd]
          have hid : idxDb = (idxDb - 1) + 1 := by omega
          rw [hid]
          simp only [push]
          exact ho
        have hTotal : ∃ md ∈ m.sp.elemFixedVars, md.var = sv ∧ md.outerSort = some gO ∧
            m.efTotal s md := ⟨ef, hefmem, hvar, houtEf, hhold.1⟩
        exact setFresh_singleAdd1 m s t br envPre envUpd vExpr k vVal sv gO idxDb
          o keyPath valPath elemExpr hupdFn henvUpd hvdef hkeyO hshape hTotal htbl
          htotalTbl hExtractKey hExtractVal
      | singleRem1 idx elemExpr =>
        obtain ⟨gOuter, v1, idxDb, houterS, hshape, hv1, hidxcond, hbound, hidxeq⟩ :=
          classifySetUpd_singleRem1 hclass
        subst v1
        rw [hout] at houterS
        injection houterS with hgEq
        subst hgEq
        simp [hclass] at hcheckH


/-! ### Section 8 proofs: step_witnessComplete assembly -/

theorem step_witnessComplete {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (m : Model d sizes V A consts) (s t : State V sizes A)
    (br : StepBranch d consts.length V)
    (hasMapWitnessForH : Bool)
    (hrel : m.StepBranchRel s t br)
    (hupdTbl : (match br.allocVal with
      | none => exprEqb (br.updates m.sp.tblVar) (.var (.inl m.sp.tblVar))
      | some vExpr => exprNeqAtom m.sp.emptyAtom br.preGuard vExpr &&
          exprEqb (br.updates m.sp.tblVar)
            (.except (.var (.inl m.sp.tblVar)) (.localVar 0) (shiftExpr 2 vExpr))) = true)
    (htotal : m.tblTotal s) (hmap : m.mapDefaultsHold s) (helem : m.elemFixedHold s)
    (hmapAll : ∀ (v : V) (outer : Option (Fin d)) (vp : List Nat) (sent : Nat),
      WitnessSource.mapSource v outer vp sent ∈ m.sp.witnessSources →
      (checkMapWitnessStep sizes br v outer vp sent).1 = true)
    (hsetAll : ∀ (v : V) (outer : Option (Fin d)) (kp vp : List Nat),
      WitnessSource.setSource v outer kp vp ∈ m.sp.witnessSources →
      (checkSetWitnessStep sizes br v outer kp vp hasMapWitnessForH).1 = true)
    (hmapValid : ∀ (v : V) (outer : Option (Fin d)) (vp : List Nat) (sent : Nat),
      WitnessSource.mapSource v outer vp sent ∈ m.sp.witnessSources →
      (∃ md ∈ m.sp.mapDefaults, md.var = v ∧ md.outerSort = outer ∧
        md.defaultAtom = sent) ∧
      (match outer with | none => True | some g => 0 < sizes g))
    (hsetValid : ∀ (v : V) (outer : Option (Fin d)) (kp vp : List Nat),
      WitnessSource.setSource v outer kp vp ∈ m.sp.witnessSources →
      (∃ ef ∈ m.sp.elemFixedVars, ef.var = v ∧ ef.outerSort = outer) ∧
      (match outer with | none => True | some g => 0 < sizes g))
    (hfresh : br.allocVal.isSome = true →
      ∃ ws ∈ m.sp.witnessSources,
        match ws with
        | .mapSource v outer vp sent =>
            (checkMapWitnessStep sizes br v outer vp sent).2 = true
        | .setSource v outer kp vp =>
            (checkSetWitnessStep sizes br v outer kp vp hasMapWitnessForH).2 = true)
    (hsoundOld : m.witnessSound s)
    (hcompleteOld : m.witnessComplete s) :
    m.witnessComplete t := by
  intro k' hne'
  cases halloc : br.allocVal with
  | none =>
    have hupdTbl' := hupdTbl
    simp only [halloc] at hupdTbl'
    obtain ⟨envPre, envUpd, hbounds, hpre, henvUpd, hpost, hupdFn, htblEq⟩ :=
      step_none_tbl_update m s t br hrel halloc hupdTbl'
    have hnewEq : m.tblEntry t k' = m.tblEntry s k' := by
      unfold Model.tblEntry
      rw [htblEq]
    have hneOld : m.tblEntry s k' ≠ m.emptyV := by
      rwa [hnewEq] at hne'
    obtain ⟨ws, hws, hhas⟩ := hcompleteOld k' hneOld
    refine ⟨ws, hws, ?_⟩
    cases ws with
    | mapSource v outer vp sent =>
      rcases hmapValid v outer vp sent hws with ⟨hmd, hnon⟩
      exact mapSource_stepHas m s t br v outer vp sent hrel hupdTbl htotal hmap
        (hmapAll v outer vp sent hws) hmd
        (by cases outer <;> simp_all) (hsoundOld _ hws) hhas
    | setSource v outer kp vp =>
      rcases hsetValid v outer kp vp hws with ⟨hef, hnon⟩
      exact witnessSetSource_stepHas_none m s t br v outer kp vp
        hasMapWitnessForH hrel halloc hupdTbl' (hsetAll v outer kp vp hws) hhas
  | some vExpr =>
    have hupdTbl' := hupdTbl
    simp only [halloc, Bool.and_eq_true] at hupdTbl'
    rcases hupdTbl' with ⟨hne, hupdEq⟩
    obtain ⟨envPre, envUpd, k, vVal, hbounds, hpre, hvdef, hvne, hkalloc,
      henvUpd, hpost, hupdFn, htbl⟩ :=
      step_some_tbl_update m s t br vExpr hrel halloc hne hupdEq htotal
    by_cases hkk : k' = k
    · subst k'
      obtain ⟨ws, hws, hflag⟩ := hfresh (by simp [halloc])
      refine ⟨ws, hws, ?_⟩
      cases ws with
      | mapSource v outer vp sent =>
        rcases hmapValid v outer vp sent hws with ⟨hmd, hnon⟩
        exact mapSource_stepHasFresh m s t br v outer vp sent vExpr halloc
          envPre envUpd k vVal hbounds hupdFn henvUpd hvdef hpre hpost htbl
          htotal hmap hflag hmd (by cases outer <;> simp_all)
      | setSource v outer kp vp =>
        rcases hsetValid v outer kp vp hws with ⟨hef, hnon⟩
        exact setSource_stepHasFresh m s t br v outer kp vp hasMapWitnessForH
          vExpr halloc envPre envUpd k vVal hbounds hupdFn henvUpd hvdef
          htbl htotal helem hflag hef (by cases outer <;> simp_all)
    · have hkeyNe : m.keyV k' ≠ m.keyV k := fun heq => hkk (keyV_inj heq)
      have hnewTblOther : m.tblEntry t k' = m.tblEntry s k' := by
        unfold Model.tblEntry
        rw [htbl]
        simp only [Model.keyV]
        exact Val.apply_update_ne htotal.1 (by simpa [Model.keyV] using hkeyNe) vVal
      have hneOld : m.tblEntry s k' ≠ m.emptyV := by
        rwa [hnewTblOther] at hne'
      obtain ⟨ws, hws, hhas⟩ := hcompleteOld k' hneOld
      refine ⟨ws, hws, ?_⟩
      cases ws with
      | mapSource v outer vp sent =>
        rcases hmapValid v outer vp sent hws with ⟨hmd, hnon⟩
        exact mapSource_stepHas m s t br v outer vp sent hrel hupdTbl htotal hmap
          (hmapAll v outer vp sent hws) hmd
          (by cases outer <;> simp_all) (hsoundOld _ hws) hhas
      | setSource v outer kp vp =>
        rcases hsetValid v outer kp vp hws with ⟨hef, hnon⟩
        exact witnessSetSource_stepHas_some m s t br v outer kp vp
          hasMapWitnessForH vExpr halloc envPre envUpd k vVal hbounds hupdFn
          henvUpd hvdef hpost htbl htotal helem (hsetAll v outer kp vp hws) hef
          (by cases outer <;> simp_all) hkeyNe hhas


/-! ### Section 8 proofs: witness source validation extraction -/

def OuterNonempty {d : Nat} (sizes : Fin d → Nat) (outer : Option (Fin d)) : Prop :=
  match outer with
  | none => True
  | some g => 0 < sizes g

theorem outerNonempty_of_bool {d : Nat} {sizes : Fin d → Nat} {outer : Option (Fin d)}
    (h : (match outer with | none => true | some g => decide (sizes g > 0)) = true) :
    OuterNonempty sizes outer := by
  cases outer with
  | none => trivial
  | some g =>
      unfold OuterNonempty
      exact of_decide_eq_true (by simpa using h)

theorem witnessSources_valid_of_all {d : Nat} {sizes : Fin d → Nat} {V A : Type}
    [HasNatAtom A] [DecidableEq V] {consts : List (ConstVal sizes)}
    (sp : Spec d sizes V consts)
    (hbeqV : ∀ {a b : V}, (a == b) = true → a = b)
    (hsources : sp.witnessSources.all (fun ws =>
      match ws with
      | WitnessSource.mapSource v outer _ sent =>
          (sp.retained v &&
              (match outer with
               | none => true
               | some gO => decide (sizes gO > 0))) &&
            sp.mapDefaults.any (fun md =>
              md.var == v && md.outerSort == outer && md.defaultAtom == sent)
      | WitnessSource.setSource v outer _ _ =>
          (sp.retained v &&
              (match outer with
               | none => true
               | some gO => decide (sizes gO > 0))) &&
            sp.elemFixedVars.any (fun ef => ef.var == v && ef.outerSort == outer)) = true) :
    (∀ (v : V) (outer : Option (Fin d)) (vp : List Nat) (sent : Nat),
      WitnessSource.mapSource v outer vp sent ∈ sp.witnessSources →
      (∃ md ∈ sp.mapDefaults, md.var = v ∧ md.outerSort = outer ∧
        md.defaultAtom = sent) ∧
      OuterNonempty sizes outer) ∧
    (∀ (v : V) (outer : Option (Fin d)) (kp vp : List Nat),
      WitnessSource.setSource v outer kp vp ∈ sp.witnessSources →
      (∃ ef ∈ sp.elemFixedVars, ef.var = v ∧ ef.outerSort = outer) ∧
      OuterNonempty sizes outer) := by
  constructor
  · intro v outer vp sent hws
    have h := List.all_eq_true.mp hsources _ hws
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨_hret, hnon⟩, hmdAny⟩
    have hnon' : OuterNonempty sizes outer := outerNonempty_of_bool hnon
    obtain ⟨md, hmdmem, hmdcond⟩ := List.any_eq_true.mp hmdAny
    simp only [Bool.and_eq_true] at hmdcond
    rcases hmdcond with ⟨⟨hvar, houter⟩, hdef⟩
    exact ⟨⟨md, hmdmem, hbeqV hvar, beq_iff_eq.mp houter,
      by simpa using hdef⟩, hnon'⟩
  · intro v outer kp vp hws
    have h := List.all_eq_true.mp hsources _ hws
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨_hret, hnon⟩, hefAny⟩
    have hnon' : OuterNonempty sizes outer := outerNonempty_of_bool hnon
    obtain ⟨ef, hefmem, hefcond⟩ := List.any_eq_true.mp hefAny
    simp only [Bool.and_eq_true] at hefcond
    rcases hefcond with ⟨hvar, houter⟩
    exact ⟨⟨ef, hefmem, hbeqV hvar, beq_iff_eq.mp houter⟩, hnon'⟩


/-! ### Section 8 proofs: witness step-check extraction -/

theorem witnessChecks_extract {d : Nat} {sizes : Fin d → Nat} {V : Type} [DecidableEq V]
    {consts : List (ConstVal sizes)} (sp : Spec d sizes V consts)
    (b : StepBranch d consts.length V)
    (h : (sp.retained sp.tblVar ||
      let mapChecks := sp.witnessSources.map (fun ws =>
        match ws with
        | .mapSource v outer vp sent => checkMapWitnessStep sizes b v outer vp sent
        | .setSource _ _ _ _ => (true, false))
      let mapAllOk := mapChecks.all Prod.fst
      let hasMapWitnessH := mapChecks.any Prod.snd
      let setChecks := sp.witnessSources.map (fun ws =>
        match ws with
        | .setSource v outer kp vp => checkSetWitnessStep sizes b v outer kp vp hasMapWitnessH
        | .mapSource _ _ _ _ => (true, false))
      let setAllOk := setChecks.all Prod.fst
      let hasAnyWitnessH := hasMapWitnessH || setChecks.any Prod.snd
      mapAllOk && setAllOk && (!b.allocVal.isSome || hasAnyWitnessH)) = true)
    (homit : sp.retained sp.tblVar = false) :
    (∀ (v : V) (outer : Option (Fin d)) (vp : List Nat) (sent : Nat),
      WitnessSource.mapSource v outer vp sent ∈ sp.witnessSources →
      (checkMapWitnessStep sizes b v outer vp sent).1 = true) ∧
    (∀ (v : V) (outer : Option (Fin d)) (kp vp : List Nat),
      WitnessSource.setSource v outer kp vp ∈ sp.witnessSources →
      (checkSetWitnessStep sizes b v outer kp vp
        ((sp.witnessSources.map (fun ws =>
          match ws with
          | WitnessSource.mapSource v outer vp sent => checkMapWitnessStep sizes b v outer vp sent
          | WitnessSource.setSource _ _ _ _ => (true, false))).any Prod.snd)).1 = true) ∧
    (b.allocVal.isSome = true →
      ∃ ws ∈ sp.witnessSources,
        match ws with
        | WitnessSource.mapSource v outer vp sent =>
            (checkMapWitnessStep sizes b v outer vp sent).2 = true
        | WitnessSource.setSource v outer kp vp =>
            (checkSetWitnessStep sizes b v outer kp vp
              ((sp.witnessSources.map (fun ws =>
                match ws with
                | WitnessSource.mapSource v outer vp sent =>
                    checkMapWitnessStep sizes b v outer vp sent
                | WitnessSource.setSource _ _ _ _ => (true, false))).any Prod.snd)).2 = true) := by
  have h' := h
  rw [homit] at h'
  simp only [Bool.false_or] at h'
  rw [Bool.and_eq_true, Bool.and_eq_true] at h'
  rcases h' with ⟨⟨hmapAllOk, hsetAllOk⟩, hnonEmpty⟩
  have hmapAll : ∀ (v : V) (outer : Option (Fin d)) (vp : List Nat) (sent : Nat),
      WitnessSource.mapSource v outer vp sent ∈ sp.witnessSources →
      (checkMapWitnessStep sizes b v outer vp sent).1 = true := by
    intro v outer vp sent hws
    have hmem := List.mem_map_of_mem (l := sp.witnessSources)
      (f := fun ws =>
        match ws with
        | WitnessSource.mapSource v outer vp sent => checkMapWitnessStep sizes b v outer vp sent
        | WitnessSource.setSource _ _ _ _ => (true, false)) hws
    have hm := List.all_eq_true.mp hmapAllOk _ hmem
    simpa using hm
  have hsetAll : ∀ (v : V) (outer : Option (Fin d)) (kp vp : List Nat),
      WitnessSource.setSource v outer kp vp ∈ sp.witnessSources →
      (checkSetWitnessStep sizes b v outer kp vp
        ((sp.witnessSources.map (fun ws =>
          match ws with
          | WitnessSource.mapSource v outer vp sent => checkMapWitnessStep sizes b v outer vp sent
          | WitnessSource.setSource _ _ _ _ => (true, false))).any Prod.snd)).1 = true := by
    intro v outer kp vp hws
    have hmem := List.mem_map_of_mem (l := sp.witnessSources)
      (f := fun ws =>
        match ws with
        | WitnessSource.setSource v outer kp vp =>
            checkSetWitnessStep sizes b v outer kp vp
              ((sp.witnessSources.map (fun ws =>
                match ws with
                | WitnessSource.mapSource v outer vp sent => checkMapWitnessStep sizes b v outer vp sent
                | WitnessSource.setSource _ _ _ _ => (true, false))).any Prod.snd)
        | WitnessSource.mapSource _ _ _ _ => (true, false)) hws
    have hs := List.all_eq_true.mp hsetAllOk _ hmem
    exact hs
  refine ⟨hmapAll, hsetAll, ?_⟩
  intro hisSome
  rw [Bool.or_eq_true] at hnonEmpty
  rcases hnonEmpty with hno | hhasAny
  · simp [hisSome] at hno
  · simp only [Bool.or_eq_true] at hhasAny
    rcases hhasAny with hmapFlag | hsetFlag
    · obtain ⟨p, hp, hflag⟩ := List.any_eq_true.mp hmapFlag
      obtain ⟨ws, hws, rfl⟩ := List.mem_map.mp hp
      refine ⟨ws, hws, ?_⟩
      cases ws with
      | mapSource v outer vp sent => exact hflag
      | setSource v outer kp vp => simp at hflag
    · obtain ⟨p, hp, hflag⟩ := List.any_eq_true.mp hsetFlag
      obtain ⟨ws, hws, rfl⟩ := List.mem_map.mp hp
      refine ⟨ws, hws, ?_⟩
      cases ws with
      | mapSource v outer vp sent => simp at hflag
      | setSource v outer kp vp => exact hflag


/-! ### Section 8 proofs: next_valid wiring -/
namespace Model
variable {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
  {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)

theorem next_valid (s t : State V sizes A) (hnext : m.rawConcrete.next s t)
    (hvalid : m.valid s) : m.valid t := by
  rcases hnext with ⟨br, hbrMem, hrel⟩
  have h := m.hcheck
  unfold checkModel at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hA, hmdOuter⟩, hefOuter⟩, hvars⟩, hwitSrc⟩, hinit⟩, hstep⟩, hlastAll⟩
  rcases hA with ⟨hconsts, hsizes⟩
  have hstepBr := hstep br hbrMem
  rcases hstepBr with ⟨⟨⟨⟨⟨⟨hcb, hupdTbl⟩, hlastUpd⟩, hmapClass⟩, hsetClass⟩, hwitStep⟩, hlastIndiff⟩
  have hnoAllocOuter : ∀ (ef : ElemFixedSpec d V), ef ∈ m.sp.elemFixedVars →
      ∀ g : Fin d, ef.outerSort = some g → g ≠ m.sp.gAlloc := by
    intro ef hefmem g hg
    have hc := hefOuter ef hefmem
    rw [hg] at hc
    exact bne_iff_ne.mp hc
  unfold Model.valid at hvalid ⊢
  rcases hvalid with ⟨htotal, hinj, hfree, hmap, helem, hlast, hwitS, hwitC⟩
  have hcore := step_core_valid m s t br hrel hupdTbl hlastUpd hmapClass hconsts hcb
    htotal hinj hfree hmap helem hlast
  rcases hcore with ⟨htotalT, hinjT, hfreeT, hmapT, hlastT⟩
  have helemT := step_elemFixedHold m s t br hrel hupdTbl hfree htotal hinj hmap
    helem hconsts hcb hsetClass hnoAllocOuter
  refine ⟨htotalT, hinjT, hfreeT, hmapT, helemT, hlastT, ?_, ?_⟩
  · intro homit
    have hret : m.sp.retained m.sp.tblVar = false := by
      unfold Model.omitTbl at homit
      exact homit
    have hwitE := hwitStep
    simp only [Bool.not_not] at hwitE
    have hsrcAll := hwitSrc
    simp only [Bool.not_not, hret, Bool.false_or] at hsrcAll
    obtain ⟨hmapValidFull, hsetValidFull⟩ :=
      witnessSources_valid_of_all (A := A) m.sp (fun {a b : V} h => beq_iff_eq.mp h) hsrcAll
    obtain ⟨hmapAll0, hsetAll0, hfresh0⟩ :=
      witnessChecks_extract m.sp br hwitE hret
    have hmapValid0 : ∀ (v : V) (outer : Option (Fin d)) (vp : List Nat) (sent : Nat),
        WitnessSource.mapSource v outer vp sent ∈ m.sp.witnessSources →
        ∃ md ∈ m.sp.mapDefaults, md.var = v ∧ md.outerSort = outer ∧
          md.defaultAtom = sent := by
      intro v outer vp sent hws
      exact (hmapValidFull v outer vp sent hws).1
    have hsetValid0 : ∀ (v : V) (outer : Option (Fin d)) (kp vp : List Nat),
        WitnessSource.setSource v outer kp vp ∈ m.sp.witnessSources →
        ∃ ef ∈ m.sp.elemFixedVars, ef.var = v ∧ ef.outerSort = outer := by
      intro v outer kp vp hws
      exact (hsetValidFull v outer kp vp hws).1
    exact step_witnessSound m s t br
      ((m.sp.witnessSources.map (fun ws =>
        match ws with
        | WitnessSource.mapSource v outer vp sent => checkMapWitnessStep sizes br v outer vp sent
        | WitnessSource.setSource _ _ _ _ => (true, false))).any Prod.snd)
      hrel hupdTbl htotal hmap helem hmapAll0 hsetAll0 hmapValid0 hsetValid0
      (hwitS homit)
  · intro homit
    have hret : m.sp.retained m.sp.tblVar = false := by
      unfold Model.omitTbl at homit
      exact homit
    have hwitE := hwitStep
    simp only [Bool.not_not] at hwitE
    have hsrcAll := hwitSrc
    simp only [Bool.not_not, hret, Bool.false_or] at hsrcAll
    obtain ⟨hmapValidFull, hsetValidFull⟩ :=
      witnessSources_valid_of_all (A := A) m.sp (fun {a b : V} h => beq_iff_eq.mp h) hsrcAll
    obtain ⟨hmapAll0, hsetAll0, hfresh0⟩ :=
      witnessChecks_extract m.sp br hwitE hret
    exact step_witnessComplete m s t br
      ((m.sp.witnessSources.map (fun ws =>
        match ws with
        | WitnessSource.mapSource v outer vp sent => checkMapWitnessStep sizes br v outer vp sent
        | WitnessSource.setSource _ _ _ _ => (true, false))).any Prod.snd)
      hrel hupdTbl htotal hmap helem hmapAll0 hsetAll0 hmapValidFull hsetValidFull
      hfresh0 (hwitS homit) (hwitC homit)

end Model

/-! ### Section 8 proofs: orbit equivariance helpers -/

namespace Model
variable {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
  {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)

theorem liftS_rename {p : GroupPerm sizes} (hfix : fixesConsts consts p = true)
    (s : RawState (V := V) (sizes := sizes) (A := A)) :
    m.liftS (renameState p s) = renameState p (m.liftS s) := by
  simp only [Model.liftS]
  exact liftState_rename m.sem.ops hfix s

theorem evalExpr_liftS_rename {p : GroupPerm sizes} (hfix : fixesConsts consts p = true)
    (s t : RawState (V := V) (sizes := sizes) (A := A)) (env : Env sizes A)
    (e : Expr d (ExtVar V consts.length)) :
    evalExpr m.sem.ops (m.liftS (renameState p s)) (m.liftS (renameState p t))
        (renameEnv p env) e =
      renameVal p (evalExpr m.sem.ops (m.liftS s) (m.liftS t) env e) := by
  rw [m.liftS_rename hfix s, m.liftS_rename hfix t]
  exact evalExpr_equivariant p m.sem.ops (m.liftS s) (m.liftS t) env e

theorem evalForm_liftS_rename {p : GroupPerm sizes} (hfix : fixesConsts consts p = true)
    (s t : RawState (V := V) (sizes := sizes) (A := A)) (env : Env sizes A)
    (f : Form d (ExtVar V consts.length)) :
    evalForm m.sem.ops (m.liftS (renameState p s)) (m.liftS (renameState p t))
        (renameEnv p env) f ↔
      evalForm m.sem.ops (m.liftS s) (m.liftS t) env f := by
  rw [m.liftS_rename hfix s, m.liftS_rename hfix t]
  exact evalForm_equivariant p m.sem.ops (m.liftS s) (m.liftS t) env f

theorem evalSetPred_liftS_rename {p : GroupPerm sizes} (hfix : fixesConsts consts p = true)
    (s : RawState (V := V) (sizes := sizes) (A := A)) (env : Env sizes A)
    (dom : SetPred d (ExtVar V consts.length)) (v : Val sizes A) :
    evalSetPred m.sem.ops (m.liftS (renameState p s)) (m.liftS (renameState p s))
        (renameEnv p env) dom (renameVal p v) ↔
      evalSetPred m.sem.ops (m.liftS s) (m.liftS s) env dom v := by
  rw [m.liftS_rename hfix s]
  exact evalSetPred_equivariant p m.sem.ops (m.liftS s) (m.liftS s) env dom v

theorem EvalBound_rename {p : GroupPerm sizes} (hfix : fixesConsts consts p = true)
    {s : RawState (V := V) (sizes := sizes) (A := A)} {env : Env sizes A}
    {b : StepBound d consts.length V} {w : Val sizes A}
    (h : EvalBound m s env b w) :
    EvalBound m (renameState p s) (renameEnv p env) b (renameVal p w) := by
  cases b with
  | freeDom dom =>
    have hs := m.liftS_rename hfix s
    simp only [EvalBound] at h ⊢
    have hEq : evalSetPred m.sem.ops (m.liftS (renameState p s)) (m.liftS (renameState p s))
        (renameEnv p env) dom (renameVal p w) ↔
        evalSetPred m.sem.ops (m.liftS s) (m.liftS s) env dom w :=
      m.evalSetPred_liftS_rename hfix s env dom w
    exact hEq.mpr h
  | allocSortKey =>
    simp only [EvalBound] at h ⊢
    rcases h with ⟨k, rfl⟩
    exact ⟨(p m.sp.gAlloc).toFun k, (Val.rename_key p ⟨m.sp.gAlloc, k⟩).symm⟩
  | memSetVar sv =>
    simp only [EvalBound] at h ⊢
    simp only [Model.liftS, liftState, renameState] at h ⊢
    exact (Val.mem_rename p w (s sv)).mpr h
  | memMapSetVar sv idx =>
    simp only [EvalBound] at h ⊢
    rw [m.evalExpr_liftS_rename hfix s s env idx]
    simp only [renameState, liftState, Model.liftS] at h ⊢
    rw [Val.apply_rename]
    exact (Val.mem_rename p w (Val.apply (s sv) (evalExpr m.sem.ops (liftState consts m.sem.ops s)
      (liftState consts m.sem.ops s) env idx))).mpr h

theorem EvalBounds_rename {p : GroupPerm sizes} (hfix : fixesConsts consts p = true)
    {s : RawState (V := V) (sizes := sizes) (A := A)}
    (bs : List (StepBound d consts.length V)) :
    ∀ {env env' : Env sizes A},
      EvalBounds m s bs env env' →
      EvalBounds m (renameState p s) bs (renameEnv p env) (renameEnv p env') := by
  induction bs with
  | nil =>
    intro env env' h
    simp only [EvalBounds] at h ⊢
    rw [h]
  | cons b bs ih =>
    intro env env' h
    simp only [EvalBounds] at h ⊢
    rcases h with ⟨w, hb, hbs⟩
    refine ⟨renameVal p w, m.EvalBound_rename hfix hb, ?_⟩
    have hpush : renameEnv p (push env w) = push (renameEnv p env) (renameVal p w) := by
      funext i
      cases i with
      | zero => rfl
      | succ j => rfl
    rw [← hpush]
    exact ih hbs

end Model

/-! ### Section 8 proofs: free-swap invariance under renaming -/

theorem swapPerm_conj_then {d : Nat} {sizes : Fin d → Nat} (g0 : Fin d)
    (p : GroupPerm sizes) (a b : Fin (sizes g0)) :
    p.then (swapPerm g0 a b) =
      (swapPerm g0 ((p g0).invFun a) ((p g0).invFun b)).then p := by
  apply GroupPerm.ext
  intro g
  by_cases hg : g = g0
  · subst g
    intro i
    simp only [GroupPerm.then, Permutation.then, swapPerm, ↓reduceDIte]
    simp only [swapFin]
    have ha : (p g0).toFun ((p g0).invFun a) = a := (p g0).right a
    have hb : (p g0).toFun ((p g0).invFun b) = b := (p g0).right b
    by_cases hab : a = b
    · subst b
      by_cases hpi : (p g0).toFun i = a
      · have hia : i = (p g0).invFun a := by
          have := congrArg (p g0).invFun hpi
          rw [(p g0).left] at this
          exact this
        simp [swapFin, hpi, hia, ha]
      · have hia : i ≠ (p g0).invFun a := by
          intro h
          apply hpi
          rw [h]
          exact ha
        simp [swapFin, hpi, hia]
    · have ha0b0 : (p g0).invFun a ≠ (p g0).invFun b := by
        intro h
        apply hab
        rw [← ha, ← hb, h]
      by_cases hia : i = (p g0).invFun a
      · rw [hia]
        simp [ha, hb, ha0b0, hab]
      · by_cases hib : i = (p g0).invFun b
        · rw [hib]
          have hab' : b ≠ a := fun h => hab h.symm
          have hb0a0 : (p g0).invFun b ≠ (p g0).invFun a := fun h => ha0b0 h.symm
          simp [ha, hb, ha0b0, hab, hab', hb0a0, hia]
        · have hneA : (p g0).toFun i ≠ a := by
            intro h
            apply hia
            have := congrArg (p g0).invFun h
            rw [(p g0).left] at this
            exact this
          have hneB : (p g0).toFun i ≠ b := by
            intro h
            apply hib
            have := congrArg (p g0).invFun h
            rw [(p g0).left] at this
            exact this
          simp [hia, hib, hneA, hneB]
  · intro i
    simp [GroupPerm.then, Permutation.then, Permutation.identity, swapPerm, hg]

namespace Model
variable {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
  {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)

theorem freeSwap_rename (s : RawState (V := V) (sizes := sizes) (A := A))
    (hs : m.freeSwap s) (p : GroupPerm sizes) :
    m.freeSwap (renameState p s) := by
  intro a b ha hb v
  let a0 : Fin (sizes m.sp.gAlloc) := (p m.sp.gAlloc).invFun a
  let b0 : Fin (sizes m.sp.gAlloc) := (p m.sp.gAlloc).invFun b
  have hpA : (p m.sp.gAlloc).toFun a0 = a := (p m.sp.gAlloc).right a
  have hpB : (p m.sp.gAlloc).toFun b0 = b := (p m.sp.gAlloc).right b
  have hempty : renameVal p m.emptyV = m.emptyV := by
    simp only [Model.emptyV, Val.rename_atom]
  have hEntryRename : ∀ k : Fin (sizes m.sp.gAlloc),
      m.tblEntry (renameState p s) ((p m.sp.gAlloc).toFun k) =
        renameVal p (m.tblEntry s k) := by
    intro k
    unfold Model.tblEntry
    change Val.apply (renameVal p (s m.sp.tblVar))
      (Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).toFun k⟩) =
      renameVal p (Val.apply (s m.sp.tblVar) (Val.key ⟨m.sp.gAlloc, k⟩))
    have hkey : Val.key (A := A) ⟨m.sp.gAlloc, (p m.sp.gAlloc).toFun k⟩ =
        renameVal p (Val.key ⟨m.sp.gAlloc, k⟩) := (Val.rename_key p ⟨m.sp.gAlloc, k⟩).symm
    rw [hkey, Val.apply_rename]
  have hfa : m.tblEntry s a0 = m.emptyV := by
    have h1 := hEntryRename a0
    rw [hpA] at h1
    have heq : renameVal p (m.tblEntry s a0) = renameVal p m.emptyV := by
      rw [← h1, ha, hempty]
    exact (renameVal_injective p).mp heq
  have hfb : m.tblEntry s b0 = m.emptyV := by
    have h1 := hEntryRename b0
    rw [hpB] at h1
    have heq : renameVal p (m.tblEntry s b0) = renameVal p m.emptyV := by
      rw [← h1, hb, hempty]
    exact (renameVal_injective p).mp heq
  have hstate : renameState (swapPerm m.sp.gAlloc a0 b0) s = s := by
    funext x
    exact hs a0 b0 hfa hfb x
  have hgroup := swapPerm_conj_then m.sp.gAlloc p a b
  calc
    renameVal (swapPerm m.sp.gAlloc a b) (renameState p s v)
      = renameState (swapPerm m.sp.gAlloc a b) (renameState p s) v := rfl
    _ = renameState (p.then (swapPerm m.sp.gAlloc a b)) s v := by
          rw [(renameState_then p (swapPerm m.sp.gAlloc a b) s).symm]
    _ = renameState ((swapPerm m.sp.gAlloc ((p m.sp.gAlloc).invFun a)
          ((p m.sp.gAlloc).invFun b)).then p) s v := by rw [hgroup]
    _ = renameState p (renameState (swapPerm m.sp.gAlloc a0 b0) s) v := by
          rw [renameState_then]
    _ = renameState p s v := by rw [hstate]

end Model


/-! ### Section 8 proofs: allocator orbit helper lemmas -/

namespace Model
variable {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
  {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)

theorem emptyV_rename (p : GroupPerm sizes) : renameVal p m.emptyV = m.emptyV := by
  simp only [Model.emptyV, Val.rename_atom]

theorem tblEntry_rename_apply (s : RawState (V := V) (sizes := sizes) (A := A))
    (p : GroupPerm sizes) (k : Fin (sizes m.sp.gAlloc)) :
    m.tblEntry (renameState p s) ((p m.sp.gAlloc).toFun k) =
      renameVal p (m.tblEntry s k) := by
  unfold Model.tblEntry
  change Val.apply (renameVal p (s m.sp.tblVar))
    (Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).toFun k⟩) =
    renameVal p (Val.apply (s m.sp.tblVar) (Val.key ⟨m.sp.gAlloc, k⟩))
  have hkey : Val.key (A := A) ⟨m.sp.gAlloc, (p m.sp.gAlloc).toFun k⟩ =
      renameVal p (Val.key ⟨m.sp.gAlloc, k⟩) := (Val.rename_key p ⟨m.sp.gAlloc, k⟩).symm
  rw [hkey, Val.apply_rename]

theorem tblEntry_rename_inv (s : RawState (V := V) (sizes := sizes) (A := A))
    (p : GroupPerm sizes) (k : Fin (sizes m.sp.gAlloc)) :
    m.tblEntry (renameState p s) k =
      renameVal p (m.tblEntry s ((p m.sp.gAlloc).invFun k)) := by
  have h := m.tblEntry_rename_apply s p ((p m.sp.gAlloc).invFun k)
  rw [(p m.sp.gAlloc).right k] at h
  exact h

theorem tblInj_rename (s : RawState (V := V) (sizes := sizes) (A := A))
    (hs : m.tblInj s) (p : GroupPerm sizes) :
    m.tblInj (renameState p s) := by
  intro k1 k2 hne heq
  have hne' : m.tblEntry s ((p m.sp.gAlloc).invFun k1) ≠ m.emptyV := by
    intro he
    apply hne
    rw [m.tblEntry_rename_inv s p k1, he, m.emptyV_rename p]
  have hEqOld : m.tblEntry s ((p m.sp.gAlloc).invFun k1) =
      m.tblEntry s ((p m.sp.gAlloc).invFun k2) := by
    apply (renameVal_injective p).mp
    rw [← m.tblEntry_rename_inv s p k1, ← m.tblEntry_rename_inv s p k2, heq]
  have hk := hs _ _ hne' hEqOld
  have hk1 := congrArg (p m.sp.gAlloc).toFun hk
  rw [(p m.sp.gAlloc).right k1, (p m.sp.gAlloc).right k2] at hk1
  exact hk1

end Model

theorem allocKey_miss_eq {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (g0 : Fin d) (valRank : RawVal (Key sizes) A → Nat)
    (tbl emptyV v v' : Val sizes A) {k : Fin (sizes g0)}
    (h : allocKey g0 valRank tbl emptyV v = some k)
    (hmiss : ∀ k' : Fin (sizes g0), Val.apply tbl (Val.key ⟨g0, k'⟩) ≠ v)
    (hmiss' : ∀ k' : Fin (sizes g0), Val.apply tbl (Val.key ⟨g0, k'⟩) ≠ v') :
    allocKey g0 valRank tbl emptyV v' = some k := by
  classical
  unfold allocKey at h ⊢
  have hnil : (List.finRange (sizes g0)).filter
      (fun k => decide (Val.apply tbl (Val.key ⟨g0, k⟩) = v)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k _
    simp [hmiss k]
  have hnil' : (List.finRange (sizes g0)).filter
      (fun k => decide (Val.apply tbl (Val.key ⟨g0, k⟩) = v')) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k _
    simp [hmiss' k]
  simp only [hnil, hnil'] at h ⊢
  exact h


/-! ### Section 8 proofs: orbit simulation for non-allocating branches -/
namespace Model
variable {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
  {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)

theorem StepBranchRel_sim_none (s t : RawState (V := V) (sizes := sizes) (A := A))
    (br : StepBranch d consts.length V)
    (halloc : br.allocVal = none)
    (hrel : m.StepBranchRel s t br)
    {p : GroupPerm sizes} (hfix : fixesConsts consts p = true) :
    ∃ t' : RawState (V := V) (sizes := sizes) (A := A),
      m.StepBranchRel (renameState p s) t' br ∧
      SubgroupSymRule.project consts t' = SubgroupSymRule.project consts t := by
  unfold Model.StepBranchRel at hrel ⊢
  rcases hrel with ⟨envPre, envUpd, hbounds, hpre, ha, hpost, hupdFn⟩
  simp only [halloc] at ha
  subst envUpd
  let envP := renameEnv p envPre
  have hboundsP : m.EvalBounds (renameState p s) br.bounds emptyEnv envP := by
    have hb := m.EvalBounds_rename hfix br.bounds hbounds
    have hemptyR : renameEnv p (emptyEnv (sizes := sizes) (A := A)) = emptyEnv :=
      renameEnv_empty p
    simpa [envP, hemptyR] using hb
  have hpreP : evalForm m.sem.ops (m.liftS (renameState p s)) (m.liftS (renameState p s))
      envP br.preGuard := by
    have h := (m.evalForm_liftS_rename hfix s s envPre br.preGuard).mpr hpre
    simpa [envP] using h
  have hpostP : evalForm m.sem.ops (m.liftS (renameState p s)) (m.liftS (renameState p s))
      envP br.postGuard := by
    have h := (m.evalForm_liftS_rename hfix s s envPre br.postGuard).mpr hpost
    simpa [envP] using h
  refine ⟨renameState p t, ?_, ?_⟩
  · refine ⟨envP, envP, hboundsP, hpreP, ?_, hpostP, ?_⟩
    · simp only [halloc]
    · intro v
      have h := m.evalExpr_liftS_rename hfix s s envPre (br.updates v)
      have hup := hupdFn v
      change renameVal p (t v) = _
      rw [hup]
      exact h.symm
  · exact SubgroupSymRule.project_rename hfix t

end Model

/-! ### Section 9: Full `StepBranchRel` orbit simulation -/

namespace Model
variable {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] [DecidableEq V]
  {consts : List (ConstVal sizes)} (m : Model d sizes V A consts)

theorem constsFreeOfSort_hold : constsFreeOfSort m.sp.gAlloc consts = true := by
  have h := m.hcheck
  unfold checkModel at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.1.1.1.1.1.1

theorem StepBranchRel_sim (s t : RawState (V := V) (sizes := sizes) (A := A))
    (br : StepBranch d consts.length V)
    (hv : m.valid s)
    (hrel : m.StepBranchRel s t br)
    {p : GroupPerm sizes} (hfix : fixesConsts consts p = true) :
    ∃ p' : GroupPerm sizes,
      fixesConsts consts p' = true ∧
      renameState p' s = renameState p s ∧
      m.StepBranchRel (renameState p s) (renameState p' t) br := by
  unfold Model.StepBranchRel at hrel
  rcases hrel with ⟨envPre, envUpd, hbounds, hpre, ha, hpost, hupdFn⟩
  cases hallocBr : br.allocVal with
  | none =>
    simp only [hallocBr] at ha
    subst envUpd
    let envP := renameEnv p envPre
    have hboundsP : m.EvalBounds (renameState p s) br.bounds emptyEnv envP := by
      have hb := m.EvalBounds_rename hfix br.bounds hbounds
      have hemptyR : renameEnv p (emptyEnv (sizes := sizes) (A := A)) = emptyEnv :=
        renameEnv_empty p
      simpa [envP, hemptyR] using hb
    have hpreP : evalForm m.sem.ops (m.liftS (renameState p s)) (m.liftS (renameState p s))
        envP br.preGuard :=
      (m.evalForm_liftS_rename hfix s s envPre br.preGuard).mpr hpre
    have hpostP : evalForm m.sem.ops (m.liftS (renameState p s)) (m.liftS (renameState p s))
        envP br.postGuard :=
      (m.evalForm_liftS_rename hfix s s envPre br.postGuard).mpr hpost
    refine ⟨p, hfix, rfl, ?_⟩
    unfold Model.StepBranchRel
    refine ⟨envP, envP, hboundsP, hpreP, ?_, hpostP, ?_⟩
    · simp only [hallocBr]
    · intro v
      have h := m.evalExpr_liftS_rename hfix s s envPre (br.updates v)
      change renameVal p (t v) = _
      rw [hupdFn v]
      exact h.symm
  | some vExpr =>
    simp only [hallocBr] at ha
    rcases ha with ⟨hvne, k0, hk0, henvUpd⟩
    let vVal := evalExpr m.sem.ops (m.liftS s) (m.liftS s) envPre vExpr
    have htblS : m.liftS s (.inl m.sp.tblVar) = s m.sp.tblVar := rfl
    rw [htblS] at hk0
    have hinj : ∀ k1 k2 : Fin (sizes m.sp.gAlloc),
        Val.apply (s m.sp.tblVar) (Val.key ⟨m.sp.gAlloc, k1⟩) ≠ m.emptyV →
        Val.apply (s m.sp.tblVar) (Val.key ⟨m.sp.gAlloc, k1⟩) =
          Val.apply (s m.sp.tblVar) (Val.key ⟨m.sp.gAlloc, k2⟩) → k1 = k2 :=
      hv.2.1
    obtain ⟨k1, hk1, hcase⟩ := allocKey_rename m.sp.gAlloc m.sem.valRank p (s m.sp.tblVar)
      m.emptyV vVal hinj hvne (m.emptyV_rename p) hk0
    rcases hcase with ⟨_, hk1Eq⟩ | ⟨hfreePk0, hfreeK1⟩
    · -- Memo hit: pointwise equivariant with p' = p
      refine ⟨p, hfix, rfl, ?_⟩
      let envPreP := renameEnv p envPre
      let envUpdP := renameEnv p envUpd
      have hboundsP : m.EvalBounds (renameState p s) br.bounds emptyEnv envPreP := by
        have hb := m.EvalBounds_rename hfix br.bounds hbounds
        have hemptyR : renameEnv p (emptyEnv (sizes := sizes) (A := A)) = emptyEnv :=
          renameEnv_empty p
        simpa [envPreP, hemptyR] using hb
      have hpreP : evalForm m.sem.ops (m.liftS (renameState p s)) (m.liftS (renameState p s))
          envPreP br.preGuard :=
        (m.evalForm_liftS_rename hfix s s envPre br.preGuard).mpr hpre
      have hvEq : evalExpr m.sem.ops (m.liftS (renameState p s)) (m.liftS (renameState p s))
          envPreP vExpr = renameVal p vVal :=
        m.evalExpr_liftS_rename hfix s s envPre vExpr
      have hvneP : evalExpr m.sem.ops (m.liftS (renameState p s)) (m.liftS (renameState p s))
          envPreP vExpr ≠ m.emptyV := by
        rw [hvEq]
        intro heq
        apply hvne
        apply (renameVal_injective p).mp
        rw [heq, m.emptyV_rename p]
      have henvUpdP : envUpdP = push envPreP (Val.key ⟨m.sp.gAlloc, k1⟩) := by
        simp only [envUpdP, envPreP, henvUpd, hk1Eq]
        have hkey : Val.key (A := A) ⟨m.sp.gAlloc, (p m.sp.gAlloc).toFun k0⟩ =
            renameVal p (Val.key ⟨m.sp.gAlloc, k0⟩) := (Val.rename_key p ⟨m.sp.gAlloc, k0⟩).symm
        rw [hkey]
        exact renameEnv_push p envPre (Val.key ⟨m.sp.gAlloc, k0⟩)
      have hpostP : evalForm m.sem.ops (m.liftS (renameState p s)) (m.liftS (renameState p s))
          envUpdP br.postGuard :=
        (m.evalForm_liftS_rename hfix s s envUpd br.postGuard).mpr hpost
      unfold Model.StepBranchRel
      refine ⟨envPreP, envUpdP, hboundsP, hpreP, ?_, hpostP, ?_⟩
      · simp only [hallocBr]
        refine ⟨hvneP, k1, ?_, henvUpdP⟩
        rw [hvEq]
        exact hk1
      · intro v
        have h := m.evalExpr_liftS_rename hfix s s envUpd (br.updates v)
        change renameVal p (t v) = _
        rw [hupdFn v]
        exact h.symm
    · -- Fresh allocation miss: adjust by free-slot transposition τ = swap((p gAlloc)(k0), k1)
      let pk0 : Fin (sizes m.sp.gAlloc) := (p m.sp.gAlloc).toFun k0
      let τ : GroupPerm sizes := swapPerm m.sp.gAlloc pk0 k1
      let p' : GroupPerm sizes := p.then τ
      have hfixτ : fixesConsts consts τ = true :=
        fixesConsts_swapPerm m.constsFreeOfSort_hold pk0 k1
      have hfix' : fixesConsts consts p' = true :=
        fixesConsts_then consts p τ hfix hfixτ
      have hfreeP : m.freeSwap (renameState p s) :=
        m.freeSwap_rename s hv.2.2.1 p
      have hτFix : renameState τ (renameState p s) = renameState p s := by
        funext v
        exact hfreeP pk0 k1 hfreePk0 hfreeK1 v
      have hp's : renameState p' s = renameState p s := by
        rw [renameState_then p τ s, hτFix]
      have hmissOrig : ∀ k' : Fin (sizes m.sp.gAlloc),
          Val.apply (s m.sp.tblVar) (Val.key ⟨m.sp.gAlloc, k'⟩) ≠ vVal := by
        rcases allocKey_spec m.sp.gAlloc m.sem.valRank (s m.sp.tblVar) m.emptyV vVal hk0 with hhit | ⟨hno, _⟩
        · exfalso
          have h1 : m.tblEntry (renameState p s) pk0 = renameVal p (m.tblEntry s k0) :=
            m.tblEntry_rename_apply s p k0
          have h2 : m.tblEntry s k0 = m.emptyV := by
            apply (renameVal_injective p).mp
            rw [← h1, m.emptyV_rename p]
            exact hfreePk0
          exact hvne (hhit.symm.trans h2)
        · exact hno
      have hmissP : ∀ k' : Fin (sizes m.sp.gAlloc),
          Val.apply (renameVal p (s m.sp.tblVar)) (Val.key ⟨m.sp.gAlloc, k'⟩) ≠ renameVal p vVal := by
        intro k' heq
        have h1 : m.tblEntry (renameState p s) k' = renameVal p (m.tblEntry s ((p m.sp.gAlloc).invFun k')) :=
          m.tblEntry_rename_inv s p k'
        have h2 : m.tblEntry s ((p m.sp.gAlloc).invFun k') = vVal := by
          apply (renameVal_injective p).mp
          rw [← h1]
          exact heq
        exact hmissOrig ((p m.sp.gAlloc).invFun k') h2
      have hmissP' : ∀ k' : Fin (sizes m.sp.gAlloc),
          Val.apply (renameVal p (s m.sp.tblVar)) (Val.key ⟨m.sp.gAlloc, k'⟩) ≠ renameVal p' vVal := by
        intro k' heq
        have htblEq : renameVal p (s m.sp.tblVar) = renameVal p' (s m.sp.tblVar) := by
          have := congrFun hp's m.sp.tblVar
          exact this.symm
        rw [htblEq] at heq
        have h1 : m.tblEntry (renameState p' s) k' = renameVal p' (m.tblEntry s ((p' m.sp.gAlloc).invFun k')) :=
          m.tblEntry_rename_inv s p' k'
        have h2 : m.tblEntry s ((p' m.sp.gAlloc).invFun k') = vVal := by
          apply (renameVal_injective p').mp
          rw [← h1]
          exact heq
        exact hmissOrig ((p' m.sp.gAlloc).invFun k') h2
      have hk1' : allocKey m.sp.gAlloc m.sem.valRank (renameVal p (s m.sp.tblVar)) m.emptyV (renameVal p' vVal) = some k1 :=
        allocKey_miss_eq m.sp.gAlloc m.sem.valRank (renameVal p (s m.sp.tblVar)) m.emptyV
          (renameVal p vVal) (renameVal p' vVal) hk1 hmissP hmissP'
      let envPre' := renameEnv p' envPre
      let envUpd' := renameEnv p' envUpd
      have hbounds' : m.EvalBounds (renameState p s) br.bounds emptyEnv envPre' := by
        rw [← hp's]
        have hb := m.EvalBounds_rename hfix' br.bounds hbounds
        have hemptyR : renameEnv p' (emptyEnv (sizes := sizes) (A := A)) = emptyEnv :=
          renameEnv_empty p'
        simpa [envPre', hemptyR] using hb
      have hpre' : evalForm m.sem.ops (m.liftS (renameState p s)) (m.liftS (renameState p s))
          envPre' br.preGuard := by
        rw [← hp's]
        exact (m.evalForm_liftS_rename hfix' s s envPre br.preGuard).mpr hpre
      have hvEq' : evalExpr m.sem.ops (m.liftS (renameState p s)) (m.liftS (renameState p s))
          envPre' vExpr = renameVal p' vVal := by
        rw [← hp's]
        exact m.evalExpr_liftS_rename hfix' s s envPre vExpr
      have hvne' : evalExpr m.sem.ops (m.liftS (renameState p s)) (m.liftS (renameState p s))
          envPre' vExpr ≠ m.emptyV := by
        rw [hvEq']
        intro heq
        apply hvne
        apply (renameVal_injective p').mp
        rw [heq, m.emptyV_rename p']
      have hp'k0 : (p' m.sp.gAlloc).toFun k0 = k1 := by
        simp [p', τ, pk0, GroupPerm.then, Permutation.then, swapPerm, swapFin]
      have henvUpd' : envUpd' = push envPre' (Val.key ⟨m.sp.gAlloc, k1⟩) := by
        simp only [envUpd', envPre', henvUpd]
        have hkey : Val.key (A := A) ⟨m.sp.gAlloc, k1⟩ =
            renameVal p' (Val.key ⟨m.sp.gAlloc, k0⟩) := by
          rw [← hp'k0]
          exact (Val.rename_key p' ⟨m.sp.gAlloc, k0⟩).symm
        rw [hkey]
        exact renameEnv_push p' envPre (Val.key ⟨m.sp.gAlloc, k0⟩)
      have hpost' : evalForm m.sem.ops (m.liftS (renameState p s)) (m.liftS (renameState p s))
          envUpd' br.postGuard := by
        rw [← hp's]
        exact (m.evalForm_liftS_rename hfix' s s envUpd br.postGuard).mpr hpost
      refine ⟨p', hfix', hp's, ?_⟩
      unfold Model.StepBranchRel
      refine ⟨envPre', envUpd', hbounds', hpre', ?_, hpost', ?_⟩
      · simp only [hallocBr]
        refine ⟨hvne', k1, ?_, henvUpd'⟩
        rw [hvEq']
        exact hk1'
      · intro v
        have h := m.evalExpr_liftS_rename hfix' s s envUpd (br.updates v)
        rw [hp's] at h
        change renameVal p' (t v) = _
        rw [hupdFn v]
        exact h.symm

/-! ### Section 10: `lastEmptyIff`, rename preservation, & reconstructible `VIEW` -/

def lastEmptyIff (s : RawState (V := V) (sizes := sizes) (A := A)) : Prop :=
  match m.sp.lastVar with
  | none => True
  | some (lv, emptyKey) =>
      (s lv = Val.atom (m.sem.ops.atomVal emptyKey)) ↔
      (∀ k : Fin (sizes m.sp.gAlloc), m.tblEntry s k = m.emptyV)

def validState (s : RawState (V := V) (sizes := sizes) (A := A)) : Prop :=
  m.valid s ∧ m.lastEmptyIff s

theorem initial_lastEmptyIff (s : RawState (V := V) (sizes := sizes) (A := A))
    (hi : m.rawConcrete.initial s) : m.lastEmptyIff s := by
  unfold Model.lastEmptyIff
  cases hlv : m.sp.lastVar with
  | none => trivial
  | some p =>
    rcases p with ⟨lv, emptyKey⟩
    rcases hi with ⟨ib, hibMem, env, _, _, hinits⟩
    have h := m.hcheck
    unfold checkModel at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have hib := h.1.1.2 ib hibMem
    rcases hib with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, htblInit⟩, hlastInit⟩, _⟩, _⟩
    rw [hlv] at hlastInit
    have hlastEq : ib.inits lv = Expr.atom emptyKey :=
      exprEqb_ext_sound (fun {a b} hb => beq_iff_eq.mp hb) hlastInit
    have hslv : s lv = Val.atom (m.sem.ops.atomVal emptyKey) := by
      rw [hinits lv, hlastEq]
      rfl
    have htblEmpty : ∀ k : Fin (sizes m.sp.gAlloc), m.tblEntry s k = m.emptyV :=
      (init_tbl_props m (fun {a b} hb => beq_iff_eq.mp hb) s env (ib.inits m.sp.tblVar)
        (hinits m.sp.tblVar) htblInit).2
    exact ⟨fun _ => htblEmpty, fun _ => hslv⟩

theorem next_lastEmptyIff (s t : RawState (V := V) (sizes := sizes) (A := A))
    (hvs : m.valid s) (hli : m.lastEmptyIff s)
    (hnext : m.rawConcrete.next s t) : m.lastEmptyIff t := by
  unfold Model.lastEmptyIff at hli ⊢
  cases hlv : m.sp.lastVar with
  | none => trivial
  | some p =>
    rcases p with ⟨lv, emptyKey⟩
    rw [hlv] at hli
    dsimp only at hli ⊢
    rcases hnext with ⟨br, hbrMem, hrel⟩
    have h := m.hcheck
    unfold checkModel at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have hbr := h.1.2 br hbrMem
    rcases hbr with ⟨⟨⟨⟨⟨⟨_, hupdTbl⟩, hlastUpd⟩, _⟩, _⟩, _⟩, _⟩
    rw [hlv] at hlastUpd
    cases halloc : br.allocVal with
    | none =>
      rw [halloc] at hupdTbl hlastUpd
      dsimp only at hupdTbl hlastUpd
      have htblSame : br.updates m.sp.tblVar = .var (.inl m.sp.tblVar) :=
        exprEqb_ext_sound (fun {a b} hb => beq_iff_eq.mp hb) hupdTbl
      have hlvSame : br.updates lv = .var (.inl lv) :=
        exprEqb_ext_sound (fun {a b} hb => beq_iff_eq.mp hb) hlastUpd
      rcases hrel with ⟨envPre, envUpd, _, _, _, _, hupdFn⟩
      have htTbl : t m.sp.tblVar = s m.sp.tblVar := by
        rw [hupdFn m.sp.tblVar, htblSame]; rfl
      have htLv : t lv = s lv := by
        rw [hupdFn lv, hlvSame]; rfl
      have hEntryEq : ∀ k, m.tblEntry t k = m.tblEntry s k := fun k => by
        unfold Model.tblEntry; rw [htTbl]
      rw [htLv]
      simpa only [hEntryEq] using hli
    | some vExpr =>
      rw [halloc] at hupdTbl hlastUpd
      simp only [Bool.and_eq_true] at hupdTbl
      rcases hupdTbl with ⟨hneAtom, hupdTblEq⟩
      have hlvExpr : br.updates lv = .localVar 0 :=
        exprEqb_ext_sound (fun {a b} hb => beq_iff_eq.mp hb) hlastUpd
      obtain ⟨envPre, envUpd, k, vVal, _, _, _, hvne, _, henvUpd, _, hupdFn, htTbl⟩ :=
        step_some_tbl_update m s t br vExpr hrel halloc hneAtom hupdTblEq hvs.1
      have htLv : t lv = m.keyV k := by
        rw [hupdFn lv, hlvExpr, henvUpd]
        rfl
      have htLvNe : t lv ≠ Val.atom (m.sem.ops.atomVal emptyKey) := by
        rw [htLv]
        exact Val.key_ne_atom _ _
      have htEntryK : m.tblEntry t k = vVal := by
        unfold Model.tblEntry
        rw [htTbl]
        have hmem : Val.mem (m.keyV k) (Val.domain (s m.sp.tblVar)) := by
          rw [hvs.1.2]
          exact (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) (m.keyV k)).mpr
            ⟨⟨m.sp.gAlloc, k⟩, beq_self_eq_true _, rfl⟩
        exact Val.apply_update_eq hvs.1.1 hmem vVal
      have hnotAllEmpty : ¬ (∀ k' : Fin (sizes m.sp.gAlloc), m.tblEntry t k' = m.emptyV) := by
        intro hall
        exact hvne (htEntryK.symm.trans (hall k))
      exact ⟨fun h => absurd h htLvNe, fun h => absurd h hnotAllEmpty⟩

theorem initial_validState (s : RawState (V := V) (sizes := sizes) (A := A))
    (hi : m.rawConcrete.initial s) : m.validState s :=
  ⟨m.initial_valid s hi, m.initial_lastEmptyIff s hi⟩

theorem next_validState (s t : RawState (V := V) (sizes := sizes) (A := A))
    (hv : m.validState s) (hn : m.rawConcrete.next s t) : m.validState t :=
  ⟨m.next_valid s t hn hv.1, m.next_lastEmptyIff s t hv.1 hv.2 hn⟩

theorem tblTotal_rename (s : RawState (V := V) (sizes := sizes) (A := A))
    (ht : m.tblTotal s) (p : GroupPerm sizes) : m.tblTotal (renameState p s) := by
  refine ⟨Val.isSingleValuedFn_rename p (s m.sp.tblVar) |>.mpr ht.1, ?_⟩
  change Val.domain (renameVal p (s m.sp.tblVar)) = Val.groupSet (singleMask m.sp.gAlloc)
  rw [Val.domain_rename, ht.2, Val.groupSet_rename]

theorem lastValid_rename (s : RawState (V := V) (sizes := sizes) (A := A))
    (hl : m.lastValid s) (p : GroupPerm sizes) : m.lastValid (renameState p s) := by
  unfold Model.lastValid at hl ⊢
  cases hlv : m.sp.lastVar with
  | none => trivial
  | some q =>
    rcases q with ⟨lv, emptyKey⟩
    rw [hlv] at hl
    rcases hl with hAtom | ⟨k, hKey⟩
    · left
      change renameVal p (s lv) = Val.atom (m.sem.ops.atomVal emptyKey)
      rw [hAtom, Val.rename_atom]
    · right
      refine ⟨(p m.sp.gAlloc).toFun k, ?_⟩
      change renameVal p (s lv) = Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).toFun k⟩
      rw [hKey]
      exact Val.rename_key p ⟨m.sp.gAlloc, k⟩

theorem lastEmptyIff_rename (s : RawState (V := V) (sizes := sizes) (A := A))
    (hl : m.lastEmptyIff s) (p : GroupPerm sizes) : m.lastEmptyIff (renameState p s) := by
  unfold Model.lastEmptyIff at hl ⊢
  cases hlv : m.sp.lastVar with
  | none => trivial
  | some q =>
    rcases q with ⟨lv, emptyKey⟩
    rw [hlv] at hl
    have h1 : renameState p s lv = Val.atom (m.sem.ops.atomVal emptyKey) ↔
        s lv = Val.atom (m.sem.ops.atomVal emptyKey) := by
      constructor
      · intro h
        apply (renameVal_injective p).mp
        rw [Val.rename_atom]
        exact h
      · intro h
        change renameVal p (s lv) = _
        rw [h, Val.rename_atom]
    have h2 : (∀ k : Fin (sizes m.sp.gAlloc), m.tblEntry (renameState p s) k = m.emptyV) ↔
        (∀ k : Fin (sizes m.sp.gAlloc), m.tblEntry s k = m.emptyV) := by
      constructor
      · intro hall k
        have hk := hall ((p m.sp.gAlloc).toFun k)
        rw [m.tblEntry_rename_apply s p k] at hk
        apply (renameVal_injective p).mp
        rw [m.emptyV_rename p]
        exact hk
      · intro hall k
        rw [m.tblEntry_rename_inv s p k, hall _, m.emptyV_rename p]
    exact h1.trans (hl.trans h2.symm)

theorem mapEntryFlat_rename_inv (s : RawState (V := V) (sizes := sizes) (A := A))
    (p : GroupPerm sizes) (v : V) (k : Fin (sizes m.sp.gAlloc)) :
    m.mapEntryFlat (renameState p s) v k =
      renameVal p (m.mapEntryFlat s v ((p m.sp.gAlloc).invFun k)) := by
  unfold Model.mapEntryFlat
  have hkey : Val.key (A := A) ⟨m.sp.gAlloc, k⟩ =
      renameVal p (Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).invFun k⟩) := by
    have h1 := Val.rename_key (A := A) p ⟨m.sp.gAlloc, (p m.sp.gAlloc).invFun k⟩
    change renameVal p (Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).invFun k⟩) =
      Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).toFun ((p m.sp.gAlloc).invFun k)⟩ at h1
    rw [(p m.sp.gAlloc).right] at h1
    exact h1.symm
  change Val.apply (renameVal p (s v)) (Val.key ⟨m.sp.gAlloc, k⟩) = _
  rw [hkey, Val.apply_rename]

theorem mapEntryOuter_rename_inv (s : RawState (V := V) (sizes := sizes) (A := A))
    (p : GroupPerm sizes) (v : V) {gO : Fin d} (o : Fin (sizes gO)) (k : Fin (sizes m.sp.gAlloc)) :
    m.mapEntryOuter (renameState p s) v o k =
      renameVal p (m.mapEntryOuter s v ((p gO).invFun o) ((p m.sp.gAlloc).invFun k)) := by
  unfold Model.mapEntryOuter
  have hkeyO : Val.key (A := A) ⟨gO, o⟩ =
      renameVal p (Val.key ⟨gO, (p gO).invFun o⟩) := by
    have h1 := Val.rename_key (A := A) p ⟨gO, (p gO).invFun o⟩
    change renameVal p (Val.key ⟨gO, (p gO).invFun o⟩) =
      Val.key ⟨gO, (p gO).toFun ((p gO).invFun o)⟩ at h1
    rw [(p gO).right] at h1
    exact h1.symm
  have hkeyK : Val.key (A := A) ⟨m.sp.gAlloc, k⟩ =
      renameVal p (Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).invFun k⟩) := by
    have h1 := Val.rename_key (A := A) p ⟨m.sp.gAlloc, (p m.sp.gAlloc).invFun k⟩
    change renameVal p (Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).invFun k⟩) =
      Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).toFun ((p m.sp.gAlloc).invFun k)⟩ at h1
    rw [(p m.sp.gAlloc).right] at h1
    exact h1.symm
  change Val.apply (Val.apply (renameVal p (s v)) (Val.key ⟨gO, o⟩)) (Val.key ⟨m.sp.gAlloc, k⟩) = _
  rw [hkeyO, Val.apply_rename, hkeyK, Val.apply_rename]

theorem witnessSound_rename (s : RawState (V := V) (sizes := sizes) (A := A))
    (hs : m.witnessSound s) (p : GroupPerm sizes) : m.witnessSound (renameState p s) := by
  intro ws hws
  have h := hs ws hws
  cases ws with
  | mapSource v outer valPath sentinel =>
    cases outer with
    | none =>
      unfold Model.witnessMapSound at h ⊢
      dsimp only at h ⊢
      intro k hne
      rw [m.mapEntryFlat_rename_inv s p v k] at hne ⊢
      have hne' : m.mapEntryFlat s v ((p m.sp.gAlloc).invFun k) ≠ Val.atom (m.sem.ops.atomVal sentinel) := by
        intro he; apply hne; rw [he, Val.rename_atom]
      rw [m.tblEntry_rename_inv s p k, applyPathVal_rename]
      exact congrArg (renameVal p) (h ((p m.sp.gAlloc).invFun k) hne')
    | some gO =>
      unfold Model.witnessMapSound at h ⊢
      dsimp only at h ⊢
      intro o k hne
      rw [m.mapEntryOuter_rename_inv s p v o k] at hne ⊢
      have hne' : m.mapEntryOuter s v ((p gO).invFun o) ((p m.sp.gAlloc).invFun k) ≠
          Val.atom (m.sem.ops.atomVal sentinel) := by
        intro he; apply hne; rw [he, Val.rename_atom]
      rw [m.tblEntry_rename_inv s p k, applyPathVal_rename]
      exact congrArg (renameVal p) (h ((p gO).invFun o) ((p m.sp.gAlloc).invFun k) hne')
  | setSource v outer keyPath valPath =>
    cases outer with
    | none =>
      intro w hmem k hkp
      let w0 := renameVal p.inverse w
      have hw : renameVal p w0 = w := renameVal_inverse p.inverse w
      rw [← hw] at hmem hkp ⊢
      have hmem0 : Val.mem w0 (s v) := (Val.mem_rename p w0 (s v)).mp hmem
      have hkp0 : applyPathVal m.sem.ops w0 keyPath = m.keyV ((p m.sp.gAlloc).invFun k) := by
        apply (renameVal_injective p).mp
        rw [← applyPathVal_rename, hkp]
        have h1 := Val.rename_key (A := A) p ⟨m.sp.gAlloc, (p m.sp.gAlloc).invFun k⟩
        change renameVal p (Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).invFun k⟩) =
          Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).toFun ((p m.sp.gAlloc).invFun k)⟩ at h1
        rw [(p m.sp.gAlloc).right] at h1
        exact h1.symm
      obtain ⟨hne0, heq0⟩ := h w0 hmem0 ((p m.sp.gAlloc).invFun k) hkp0
      rw [m.tblEntry_rename_inv s p k, applyPathVal_rename]
      refine ⟨?_, congrArg (renameVal p) heq0⟩
      intro he; apply hne0; apply (renameVal_injective p).mp; rw [m.emptyV_rename p]; exact he
    | some gO =>
      intro o w hmem k hkp
      let w0 := renameVal p.inverse w
      have hw : renameVal p w0 = w := renameVal_inverse p.inverse w
      have hkeyO : Val.key (A := A) ⟨gO, o⟩ = renameVal p (Val.key ⟨gO, (p gO).invFun o⟩) := by
        have h1 := Val.rename_key (A := A) p ⟨gO, (p gO).invFun o⟩
        change renameVal p (Val.key ⟨gO, (p gO).invFun o⟩) =
          Val.key ⟨gO, (p gO).toFun ((p gO).invFun o)⟩ at h1
        rw [(p gO).right] at h1
        exact h1.symm
      rw [← hw] at hmem hkp ⊢
      change Val.mem (renameVal p w0) (Val.apply (renameVal p (s v)) (Val.key ⟨gO, o⟩)) at hmem
      rw [hkeyO, Val.apply_rename] at hmem
      have hmem0 : Val.mem w0 (Val.apply (s v) (Val.key ⟨gO, (p gO).invFun o⟩)) :=
        (Val.mem_rename p w0 _).mp hmem
      have hkp0 : applyPathVal m.sem.ops w0 keyPath = m.keyV ((p m.sp.gAlloc).invFun k) := by
        apply (renameVal_injective p).mp
        rw [← applyPathVal_rename, hkp]
        have h1 := Val.rename_key (A := A) p ⟨m.sp.gAlloc, (p m.sp.gAlloc).invFun k⟩
        change renameVal p (Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).invFun k⟩) =
          Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).toFun ((p m.sp.gAlloc).invFun k)⟩ at h1
        rw [(p m.sp.gAlloc).right] at h1
        exact h1.symm
      obtain ⟨hne0, heq0⟩ := h ((p gO).invFun o) w0 hmem0 ((p m.sp.gAlloc).invFun k) hkp0
      rw [m.tblEntry_rename_inv s p k, applyPathVal_rename]
      refine ⟨?_, congrArg (renameVal p) heq0⟩
      intro he; apply hne0; apply (renameVal_injective p).mp; rw [m.emptyV_rename p]; exact he

theorem witnessComplete_rename (s : RawState (V := V) (sizes := sizes) (A := A))
    (hc : m.witnessComplete s) (p : GroupPerm sizes) : m.witnessComplete (renameState p s) := by
  intro k hne
  have hne0 : m.tblEntry s ((p m.sp.gAlloc).invFun k) ≠ m.emptyV := by
    intro he; apply hne; rw [m.tblEntry_rename_inv s p k, he, m.emptyV_rename p]
  obtain ⟨ws, hwsMem, hws⟩ := hc ((p m.sp.gAlloc).invFun k) hne0
  refine ⟨ws, hwsMem, ?_⟩
  cases ws with
  | mapSource v outer valPath sentinel =>
    cases outer with
    | none =>
      rcases hws with ⟨hneE, hval⟩
      unfold Model.witnessMapHas
      dsimp only
      rw [m.mapEntryFlat_rename_inv s p v k, m.tblEntry_rename_inv s p k, applyPathVal_rename]
      refine ⟨?_, congrArg (renameVal p) hval⟩
      intro he; apply hneE; apply (renameVal_injective p).mp; rw [Val.rename_atom]; exact he
    | some gO =>
      rcases hws with ⟨o0, hneE, hval⟩
      refine ⟨(p gO).toFun o0, ?_⟩
      dsimp only
      rw [m.mapEntryOuter_rename_inv s p v ((p gO).toFun o0) k, (p gO).left o0,
        m.tblEntry_rename_inv s p k, applyPathVal_rename]
      refine ⟨?_, congrArg (renameVal p) hval⟩
      intro he; apply hneE; apply (renameVal_injective p).mp; rw [Val.rename_atom]; exact he
  | setSource v outer keyPath valPath =>
    cases outer with
    | none =>
      rcases hws with ⟨w0, hmem0, hkp0, hvp0⟩
      refine ⟨renameVal p w0, (Val.mem_rename p w0 (s v)).mpr hmem0, ?_, ?_⟩
      · rw [applyPathVal_rename, hkp0]
        have h1 := Val.rename_key (A := A) p ⟨m.sp.gAlloc, (p m.sp.gAlloc).invFun k⟩
        change renameVal p (Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).invFun k⟩) =
          Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).toFun ((p m.sp.gAlloc).invFun k)⟩ at h1
        rw [(p m.sp.gAlloc).right] at h1
        exact h1
      · rw [applyPathVal_rename, hvp0, m.tblEntry_rename_inv s p k]
    | some gO =>
      rcases hws with ⟨o0, w0, hmem0, hkp0, hvp0⟩
      refine ⟨(p gO).toFun o0, renameVal p w0, ?_, ?_, ?_⟩
      · change Val.mem (renameVal p w0) (Val.apply (renameVal p (s v)) (Val.key ⟨gO, (p gO).toFun o0⟩))
        have hkeyO : Val.key (A := A) ⟨gO, (p gO).toFun o0⟩ = renameVal p (Val.key ⟨gO, o0⟩) :=
          (Val.rename_key p ⟨gO, o0⟩).symm
        rw [hkeyO, Val.apply_rename]
        exact (Val.mem_rename p w0 _).mpr hmem0
      · rw [applyPathVal_rename, hkp0]
        have h1 := Val.rename_key (A := A) p ⟨m.sp.gAlloc, (p m.sp.gAlloc).invFun k⟩
        change renameVal p (Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).invFun k⟩) =
          Val.key ⟨m.sp.gAlloc, (p m.sp.gAlloc).toFun ((p m.sp.gAlloc).invFun k)⟩ at h1
        rw [(p m.sp.gAlloc).right] at h1
        exact h1
      · rw [applyPathVal_rename, hvp0, m.tblEntry_rename_inv s p k]

def viewState (s : RawState (V := V) (sizes := sizes) (A := A)) :
    RawState (V := V) (sizes := sizes) (A := A) :=
  fun v => if m.sp.retained v then s v else Val.err

theorem viewState_rename (p : GroupPerm sizes)
    (s : RawState (V := V) (sizes := sizes) (A := A)) :
    m.viewState (renameState p s) = renameState p (m.viewState s) := by
  funext v
  simp only [Model.viewState, renameState]
  cases m.sp.retained v <;> rfl

theorem retained_eq_of_viewState_eq {s1 s2 : RawState (V := V) (sizes := sizes) (A := A)}
    (h : m.viewState s1 = m.viewState s2) {v : V} (hv : m.sp.retained v = true) :
    s1 v = s2 v := by
  have hvEq := congrFun h v
  simp only [Model.viewState, hv, ↓reduceIte] at hvEq
  exact hvEq

theorem viewState_eq_of_retained {s1 s2 : RawState (V := V) (sizes := sizes) (A := A)}
    (h : ∀ v : V, m.sp.retained v = true → s1 v = s2 v) :
    m.viewState s1 = m.viewState s2 := by
  funext v
  simp only [Model.viewState]
  cases hr : m.sp.retained v with
  | false => rfl
  | true => exact h v hr

theorem tblVar_eq_of_viewEq {s1 s2 : RawState (V := V) (sizes := sizes) (A := A)}
    (ht1 : m.tblTotal s1) (ht2 : m.tblTotal s2)
    (hws1 : m.omitTbl → m.witnessSound s1) (hwc1 : m.omitTbl → m.witnessComplete s1)
    (hws2 : m.omitTbl → m.witnessSound s2) (hwc2 : m.omitTbl → m.witnessComplete s2)
    (hview : m.viewState s1 = m.viewState s2) :
    s1 m.sp.tblVar = s2 m.sp.tblVar := by
  cases hret : m.sp.retained m.sp.tblVar with
  | true => exact m.retained_eq_of_viewState_eq hview hret
  | false =>
    have homit : m.omitTbl := hret
    have hchk := m.hcheck
    unfold checkModel at hchk
    simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    have hwitRet : ∀ ws ∈ m.sp.witnessSources,
        match ws with
        | .mapSource v _ _ _ => m.sp.retained v = true
        | .setSource v _ _ _ => m.sp.retained v = true := by
      have hw := hchk.1.1.1.2
      simp only [hret, Bool.not_false, Bool.not_true, Bool.false_or, List.all_eq_true] at hw
      intro ws hws
      have h1 := hw ws hws
      cases ws with
      | mapSource v outer vp sent =>
        simp only [Bool.and_eq_true] at h1
        exact h1.1.1
      | setSource v outer kp vp =>
        simp only [Bool.and_eq_true] at h1
        exact h1.1.1
    have hdir : ∀ (a b : RawState (V := V) (sizes := sizes) (A := A)),
        m.witnessComplete a → m.witnessSound b → m.viewState a = m.viewState b →
        ∀ k : Fin (sizes m.sp.gAlloc), m.tblEntry a k ≠ m.emptyV → m.tblEntry a k = m.tblEntry b k := by
      intro a b hca hsb hvab k hne
      obtain ⟨ws, hwsMem, hws⟩ := hca k hne
      have hretWs := hwitRet ws hwsMem
      have hsbWs := hsb ws hwsMem
      cases ws with
      | mapSource v outer valPath sentinel =>
        have hvEq : a v = b v := m.retained_eq_of_viewState_eq hvab hretWs
        cases outer with
        | none =>
          rcases hws with ⟨hneE, hval⟩
          have hme : m.mapEntryFlat a v k = m.mapEntryFlat b v k := by
            unfold Model.mapEntryFlat; rw [hvEq]
          rw [hme] at hneE hval
          exact hval.symm.trans (hsbWs k hneE).symm
        | some gO =>
          rcases hws with ⟨o, hneE, hval⟩
          have hme : m.mapEntryOuter a v o k = m.mapEntryOuter b v o k := by
            unfold Model.mapEntryOuter; rw [hvEq]
          rw [hme] at hneE hval
          exact hval.symm.trans (hsbWs o k hneE).symm
      | setSource v outer keyPath valPath =>
        have hvEq : a v = b v := m.retained_eq_of_viewState_eq hvab hretWs
        cases outer with
        | none =>
          rcases hws with ⟨w, hmem, hkp, hvp⟩
          rw [hvEq] at hmem
          exact hvp.symm.trans (hsbWs w hmem k hkp).2.symm
        | some gO =>
          rcases hws with ⟨o, w, hmem, hkp, hvp⟩
          rw [hvEq] at hmem
          exact hvp.symm.trans (hsbWs o w hmem k hkp).2.symm
    have hEntries : ∀ k : Fin (sizes m.sp.gAlloc), m.tblEntry s1 k = m.tblEntry s2 k := by
      intro k
      by_cases h1 : m.tblEntry s1 k = m.emptyV
      · by_cases h2 : m.tblEntry s2 k = m.emptyV
        · exact h1.trans h2.symm
        · exact (hdir s2 s1 (hwc2 homit) (hws1 homit) hview.symm k h2).symm
      · exact hdir s1 s2 (hwc1 homit) (hws2 homit) hview k h1
    apply Val.fn_ext_total ht1.1 ht2.1 (ht1.2.trans ht2.2.symm)
    intro x hx
    rw [ht1.2] at hx
    rcases (Val.mem_groupSet_iff (singleMask m.sp.gAlloc) x).mp hx with ⟨⟨g, i⟩, hmask, rfl⟩
    have hg : g = m.sp.gAlloc := beq_iff_eq.mp hmask
    subst hg
    exact hEntries i

theorem tblVar_ne_lastVar {s : RawState (V := V) (sizes := sizes) (A := A)}
    (ht : m.tblTotal s) (hl : m.lastValid s)
    {lv : V} {emptyKey : Nat} (hlv : m.sp.lastVar = some (lv, emptyKey)) :
    m.sp.tblVar ≠ lv := by
  intro heq
  unfold Model.lastValid at hl
  rw [hlv, ← heq] at hl
  rcases hl with hAtom | ⟨k, hKey⟩
  · have hd := ht.2
    rw [hAtom] at hd
    have herr : Val.domain (Val.atom (m.sem.ops.atomVal emptyKey) : Val sizes A) = Val.err := rfl
    rw [herr] at hd
    have hchk := m.hcheck
    unfold checkModel at hchk
    simp only [Bool.and_eq_true] at hchk
    have hpos : sizes m.sp.gAlloc > 0 := of_decide_eq_true hchk.1.1.1.1.1.1.1.2
    have hmem : Val.mem (Val.key (A := A) ⟨m.sp.gAlloc, ⟨0, hpos⟩⟩) (Val.groupSet (singleMask m.sp.gAlloc)) :=
      (Val.mem_groupSet_iff (A := A) (singleMask m.sp.gAlloc) (Val.key ⟨m.sp.gAlloc, ⟨0, hpos⟩⟩)).mpr
        ⟨⟨m.sp.gAlloc, ⟨0, hpos⟩⟩, beq_self_eq_true _, rfl⟩
    rw [← hd] at hmem
    exact hmem
  · have hd := ht.2
    rw [hKey] at hd
    have herr : Val.domain (m.keyV k) = Val.err := rfl
    rw [herr] at hd
    have hchk := m.hcheck
    unfold checkModel at hchk
    simp only [Bool.and_eq_true] at hchk
    have hpos : sizes m.sp.gAlloc > 0 := of_decide_eq_true hchk.1.1.1.1.1.1.1.2
    have hmem : Val.mem (Val.key (A := A) ⟨m.sp.gAlloc, ⟨0, hpos⟩⟩) (Val.groupSet (singleMask m.sp.gAlloc)) :=
      (Val.mem_groupSet_iff (A := A) (singleMask m.sp.gAlloc) (Val.key ⟨m.sp.gAlloc, ⟨0, hpos⟩⟩)).mpr
        ⟨⟨m.sp.gAlloc, ⟨0, hpos⟩⟩, beq_self_eq_true _, rfl⟩
    rw [← hd] at hmem
    exact hmem

theorem agree_except_last_of_viewEq {s1 s2 : RawState (V := V) (sizes := sizes) (A := A)}
    (ht1 : m.tblTotal s1) (ht2 : m.tblTotal s2)
    (hws1 : m.omitTbl → m.witnessSound s1) (hwc1 : m.omitTbl → m.witnessComplete s1)
    (hws2 : m.omitTbl → m.witnessSound s2) (hwc2 : m.omitTbl → m.witnessComplete s2)
    (hview : m.viewState s1 = m.viewState s2) :
    ∀ v : V,
      (match m.sp.lastVar with | some (lv, _) => m.sp.retained lv = true ∨ v ≠ lv | none => True) →
      s1 v = s2 v := by
  have htblEq : s1 m.sp.tblVar = s2 m.sp.tblVar :=
    m.tblVar_eq_of_viewEq ht1 ht2 hws1 hwc1 hws2 hwc2 hview
  have hchk := m.hcheck
  unfold checkModel at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  have hvars := hchk.1.1.1.1.2
  intro v hnotLv
  have hv := (hvars v (m.completeVars v)).1
  simp only [Bool.or_eq_true] at hv
  rcases hv with (hret | htbl) | hlast
  · exact m.retained_eq_of_viewState_eq hview hret
  · rw [beq_iff_eq.mp htbl]; exact htblEq
  · cases hlv : m.sp.lastVar with
    | none => simp [hlv] at hlast
    | some q =>
      rcases q with ⟨lv, ek⟩
      rw [hlv] at hlast hnotLv
      have hvEq : v = lv := beq_iff_eq.mp hlast
      rcases hnotLv with hretLv | hne
      · rw [hvEq]; exact m.retained_eq_of_viewState_eq hview hretLv
      · exact absurd hvEq hne

theorem evalBound_lastIndiff {lv : V} {s1 s2 : RawState (V := V) (sizes := sizes) (A := A)}
    (hag : ∀ v : V, v ≠ lv → s1 v = s2 v)
    {env : Env sizes A} {b : StepBound d consts.length V} {w : Val sizes A}
    (hb : (match b with
      | .freeDom dom => setPredNoVarPred (fun ev => match ev with | .inl v => v == lv | .inr _ => false) dom
      | .allocSortKey => true
      | .memSetVar v => v != lv
      | .memMapSetVar v idx => v != lv && exprNoVarPred (fun ev => match ev with | .inl v => v == lv | .inr _ => false) idx) = true) :
    m.EvalBound s1 env b w ↔ m.EvalBound s2 env b w := by
  have hagExt : ∀ ev : ExtVar V consts.length,
      (match ev with | .inl v => v == lv | .inr _ => false) = false →
      m.liftS s1 ev = m.liftS s2 ev ∧ m.liftS s1 ev = m.liftS s2 ev := by
    intro ev hev
    cases ev with
    | inl v =>
      have hne : v ≠ lv := fun h => by subst h; simp at hev
      exact ⟨hag v hne, hag v hne⟩
    | inr i => exact ⟨rfl, rfl⟩
  cases b with
  | freeDom dom =>
    exact setPredNoVarPred_eval m.sem.ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
      hagExt (fun _ => Val.err) env dom hb w
  | allocSortKey => exact Iff.rfl
  | memSetVar v =>
    have hne : v ≠ lv := bne_iff_ne.mp hb
    simp only [EvalBound, Model.liftS, liftState, hag v hne]
  | memMapSetVar v idx =>
    simp only [Bool.and_eq_true] at hb
    have hne : v ≠ lv := bne_iff_ne.mp hb.1
    have hidx : evalExpr m.sem.ops (m.liftS s1) (m.liftS s1) env idx =
        evalExpr m.sem.ops (m.liftS s2) (m.liftS s2) env idx :=
      exprNoVarPred_eval m.sem.ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
        hagExt (fun _ => Val.err) env idx hb.2
    simp only [EvalBound, Model.liftS, liftState] at hidx ⊢
    rw [hag v hne, hidx]

theorem evalBounds_lastIndiff {lv : V} {s1 s2 : RawState (V := V) (sizes := sizes) (A := A)}
    (hag : ∀ v : V, v ≠ lv → s1 v = s2 v) :
    ∀ (bs : List (StepBound d consts.length V)) (env env' : Env sizes A),
      bs.all (fun sb => match sb with
        | .freeDom dom => setPredNoVarPred (fun ev => match ev with | .inl v => v == lv | .inr _ => false) dom
        | .allocSortKey => true
        | .memSetVar v => v != lv
        | .memMapSetVar v idx => v != lv && exprNoVarPred (fun ev => match ev with | .inl v => v == lv | .inr _ => false) idx) = true →
      (m.EvalBounds s1 bs env env' ↔ m.EvalBounds s2 bs env env')
  | [], _, _, _ => Iff.rfl
  | b :: bs, env, env', h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    unfold EvalBounds
    exact exists_congr fun w =>
      and_congr (m.evalBound_lastIndiff hag h.1) (evalBounds_lastIndiff hag bs (push env w) env' h.2)

theorem liftS_agree_of_state_agree {lv : V}
    {s1 t1 s2 t2 : RawState (V := V) (sizes := sizes) (A := A)}
    (hs : ∀ v : V, v ≠ lv → s1 v = s2 v) (ht : ∀ v : V, v ≠ lv → t1 v = t2 v) :
    ∀ ev : ExtVar V consts.length, ev ≠ .inl lv →
      m.liftS s1 ev = m.liftS s2 ev ∧ m.liftS t1 ev = m.liftS t2 ev := by
  intro ev hne
  cases ev with
  | inl v =>
    have hv : v ≠ lv := fun h => hne (congrArg Sum.inl h)
    exact ⟨hs v hv, ht v hv⟩
  | inr i => exact ⟨rfl, rfl⟩

theorem statePred_viewEq {s1 s2 : RawState (V := V) (sizes := sizes) (A := A)}
    (ht1 : m.tblTotal s1) (ht2 : m.tblTotal s2)
    (hl1 : m.lastValid s1) (hl2 : m.lastValid s2)
    (hli1 : m.lastEmptyIff s1) (hli2 : m.lastEmptyIff s2)
    (hws1 : m.omitTbl → m.witnessSound s1) (hwc1 : m.omitTbl → m.witnessComplete s1)
    (hws2 : m.omitTbl → m.witnessSound s2) (hwc2 : m.omitTbl → m.witnessComplete s2)
    (hview : m.viewState s1 = m.viewState s2) :
    (m.rawConcrete.safe s1 ↔ m.rawConcrete.safe s2) ∧
    (m.rawConstrained.initSafe s1 ↔ m.rawConstrained.initSafe s2) ∧
    (m.rawConstrained.constraint s1 ↔ m.rawConstrained.constraint s2) := by
  have hag := m.agree_except_last_of_viewEq ht1 ht2 hws1 hwc1 hws2 hwc2 hview
  have htblEq : s1 m.sp.tblVar = s2 m.sp.tblVar :=
    m.tblVar_eq_of_viewEq ht1 ht2 hws1 hwc1 hws2 hwc2 hview
  cases hlv : m.sp.lastVar with
  | none =>
    have hEq : s1 = s2 := funext fun v => hag v (by simp [hlv])
    subst hEq
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | some q =>
    rcases q with ⟨lv, emptyKey⟩
    cases hretLv : m.sp.retained lv with
    | true =>
      have hEq : s1 = s2 := funext fun v => hag v (by simp [hlv, hretLv])
      subst hEq
      exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
    | false =>
      have hagLv : ∀ v : V, v ≠ lv → s1 v = s2 v := fun v hne => hag v (by simp [hlv, hne])
      have hchk := m.hcheck
      unfold checkModel at hchk
      simp only [Bool.and_eq_true] at hchk
      have hlastAll := hchk.2
      simp only [hlv, hretLv, Bool.not_false, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hlastAll
      rcases hlastAll with ⟨⟨⟨⟨hobs, hinitObs⟩, hcons⟩, _⟩, _⟩
      have hemp : m.liftS s1 (.inl lv) = Val.atom (m.sem.ops.atomVal emptyKey) ↔
          m.liftS s2 (.inl lv) = Val.atom (m.sem.ops.atomVal emptyKey) := by
        unfold Model.lastEmptyIff at hli1 hli2
        rw [hlv] at hli1 hli2
        change s1 lv = _ ↔ s2 lv = _
        have hEntries : (∀ k, m.tblEntry s1 k = m.emptyV) ↔ (∀ k, m.tblEntry s2 k = m.emptyV) := by
          simp only [Model.tblEntry, htblEq]
        exact hli1.trans (hEntries.trans hli2.symm)
      unfold Model.lastValid at hl1 hl2
      rw [hlv] at hl1 hl2
      have hAgExt := m.liftS_agree_of_state_agree hagLv hagLv
      refine ⟨?_, ?_, ?_⟩
      · exact formLastIndiff_eval m.sem.ops lv m.sp.gAlloc emptyKey hAgExt hemp hl1 hl2 emptyEnv m.sp.obsForm hobs
      · exact formLastIndiff_eval m.sem.ops lv m.sp.gAlloc emptyKey hAgExt hemp hl1 hl2 emptyEnv m.sp.initObsForm hinitObs
      · exact formLastIndiff_eval m.sem.ops lv m.sp.gAlloc emptyKey hAgExt hemp hl1 hl2 emptyEnv m.sp.constraintForm hcons

theorem StepBranchRel_view_transfer {s1 s2 t1 : RawState (V := V) (sizes := sizes) (A := A)}
    (ht1 : m.tblTotal s1) (ht2 : m.tblTotal s2)
    (hl1 : m.lastValid s1) (hl2 : m.lastValid s2)
    (hli1 : m.lastEmptyIff s1) (hli2 : m.lastEmptyIff s2)
    (hws1 : m.omitTbl → m.witnessSound s1) (hwc1 : m.omitTbl → m.witnessComplete s1)
    (hws2 : m.omitTbl → m.witnessSound s2) (hwc2 : m.omitTbl → m.witnessComplete s2)
    (hview : m.viewState s1 = m.viewState s2)
    {br : StepBranch d consts.length V} (hbrMem : br ∈ m.sp.stepBranches)
    (hrel : m.StepBranchRel s1 t1 br) :
    ∃ t2 : RawState (V := V) (sizes := sizes) (A := A),
      m.StepBranchRel s2 t2 br ∧
      m.viewState t2 = m.viewState t1 ∧
      (m.rawConstrained.actionConstraint s2 t2 ↔ m.rawConstrained.actionConstraint s1 t1) ∧
      (m.rawConstrained.actionSafe s2 t2 ↔ m.rawConstrained.actionSafe s1 t1) := by
  have hag := m.agree_except_last_of_viewEq ht1 ht2 hws1 hwc1 hws2 hwc2 hview
  have htblEq : s1 m.sp.tblVar = s2 m.sp.tblVar :=
    m.tblVar_eq_of_viewEq ht1 ht2 hws1 hwc1 hws2 hwc2 hview
  cases hlv : m.sp.lastVar with
  | none =>
    have hEq : s1 = s2 := funext fun v => hag v (by simp [hlv])
    subst hEq
    exact ⟨t1, hrel, rfl, Iff.rfl, Iff.rfl⟩
  | some q =>
    rcases q with ⟨lv, emptyKey⟩
    cases hretLv : m.sp.retained lv with
    | true =>
      have hEq : s1 = s2 := funext fun v => hag v (by simp [hlv, hretLv])
      subst hEq
      exact ⟨t1, hrel, rfl, Iff.rfl, Iff.rfl⟩
    | false =>
      have hagLv : ∀ v : V, v ≠ lv → s1 v = s2 v := fun v hne => hag v (by simp [hlv, hne])
      have hchk := m.hcheck
      unfold checkModel at hchk
      simp only [Bool.and_eq_true, List.all_eq_true] at hchk
      have hbrIndiff := (hchk.1.2 br hbrMem).2
      simp only [hlv, hretLv, Bool.not_false, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hbrIndiff
      rcases hbrIndiff with ⟨⟨⟨⟨hboundsNo, hpreInd⟩, hpostInd⟩, hallocNo⟩, hupdsNo⟩
      have hlastAll := hchk.2
      simp only [hlv, hretLv, Bool.not_false, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hlastAll
      rcases hlastAll with ⟨⟨⟨⟨_, _⟩, _⟩, hactCons⟩, hactObs⟩
      have hemp : m.liftS s1 (.inl lv) = Val.atom (m.sem.ops.atomVal emptyKey) ↔
          m.liftS s2 (.inl lv) = Val.atom (m.sem.ops.atomVal emptyKey) := by
        unfold Model.lastEmptyIff at hli1 hli2
        rw [hlv] at hli1 hli2
        change s1 lv = _ ↔ s2 lv = _
        have hEntries : (∀ k, m.tblEntry s1 k = m.emptyV) ↔ (∀ k, m.tblEntry s2 k = m.emptyV) := by
          simp only [Model.tblEntry, htblEq]
        exact hli1.trans (hEntries.trans hli2.symm)
      unfold Model.lastValid at hl1 hl2
      rw [hlv] at hl1 hl2
      have hAgExtS := m.liftS_agree_of_state_agree hagLv hagLv
      unfold Model.StepBranchRel at hrel
      rcases hrel with ⟨envPre, envUpd, hbounds, hpre, ha, hpost, hupdFn⟩
      have hbounds2 : m.EvalBounds s2 br.bounds emptyEnv envPre :=
        (m.evalBounds_lastIndiff hagLv br.bounds emptyEnv envPre hboundsNo).mp hbounds
      have hpre2 : evalForm m.sem.ops (m.liftS s2) (m.liftS s2) envPre br.preGuard :=
        (formLastIndiff_eval m.sem.ops lv m.sp.gAlloc emptyKey hAgExtS hemp hl1 hl2 envPre br.preGuard hpreInd).mp hpre
      have hpost2 : evalForm m.sem.ops (m.liftS s2) (m.liftS s2) envUpd br.postGuard :=
        (formLastIndiff_eval m.sem.ops lv m.sp.gAlloc emptyKey hAgExtS hemp hl1 hl2 envUpd br.postGuard hpostInd).mp hpost
      let t2 : RawState (V := V) (sizes := sizes) (A := A) :=
        fun v => evalExpr m.sem.ops (m.liftS s2) (m.liftS s2) envUpd (br.updates v)
      have hAgExtSBad : ∀ ev : ExtVar V consts.length,
          (match ev with | .inl v => v == lv | .inr _ => false) = false →
          m.liftS s1 ev = m.liftS s2 ev ∧ m.liftS s1 ev = m.liftS s2 ev := by
        intro ev hev
        cases ev with
        | inl v =>
          have hne : v ≠ lv := fun h => by subst h; simp at hev
          exact ⟨hagLv v hne, hagLv v hne⟩
        | inr i => exact ⟨rfl, rfl⟩
      have htAgLv : ∀ v : V, v ≠ lv → t1 v = t2 v := by
        intro v hne
        have hvNo := (List.all_eq_true.mp hupdsNo) v (m.completeVars v)
        simp only [Bool.or_eq_true, beq_iff_eq] at hvNo
        have hvExprNo : exprNoVarPred (fun ev => match ev with | .inl v => v == lv | .inr _ => false) (br.updates v) = true :=
          hvNo.resolve_left hne
        rw [hupdFn v]
        exact exprNoVarPred_eval m.sem.ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
          hAgExtSBad (fun _ => Val.err) envUpd (br.updates v) hvExprNo
      have hviewT : m.viewState t2 = m.viewState t1 := by
        apply m.viewState_eq_of_retained
        intro v hret
        have hne : v ≠ lv := fun h => by subst h; rw [hretLv] at hret; exact Bool.noConfusion hret
        exact (htAgLv v hne).symm
      have hAgExtST := m.liftS_agree_of_state_agree hagLv htAgLv
      have ha2 : match br.allocVal with
          | none => envUpd = envPre
          | some vExpr =>
              let vVal := evalExpr m.sem.ops (m.liftS s2) (m.liftS s2) envPre vExpr
              vVal ≠ m.emptyV ∧
              ∃ k : Fin (sizes m.sp.gAlloc),
                allocKey m.sp.gAlloc m.sem.valRank (m.liftS s2 (.inl m.sp.tblVar)) m.emptyV vVal = some k ∧
                envUpd = push envPre (Val.key ⟨m.sp.gAlloc, k⟩) := by
        cases halloc : br.allocVal with
        | none =>
          simp only [halloc] at ha ⊢
          exact ha
        | some vExpr =>
          simp only [halloc] at ha hallocNo ⊢
          have hvEq : evalExpr m.sem.ops (m.liftS s1) (m.liftS s1) envPre vExpr =
              evalExpr m.sem.ops (m.liftS s2) (m.liftS s2) envPre vExpr :=
            exprNoVarPred_eval m.sem.ops (fun ev => match ev with | .inl v => v == lv | .inr _ => false)
              hAgExtSBad (fun _ => Val.err) envPre vExpr hallocNo
          have htblS : m.liftS s1 (.inl m.sp.tblVar) = m.liftS s2 (.inl m.sp.tblVar) := htblEq
          rw [← hvEq, ← htblS]
          exact ha
      refine ⟨t2, ⟨envPre, envUpd, hbounds2, hpre2, ha2, hpost2, fun _ => rfl⟩, hviewT, ?_, ?_⟩
      · exact (formLastIndiff_eval m.sem.ops lv m.sp.gAlloc emptyKey hAgExtST hemp hl1 hl2 emptyEnv
          m.sp.actionConstraintForm hactCons).symm
      · exact (formLastIndiff_eval m.sem.ops lv m.sp.gAlloc emptyKey hAgExtST hemp hl1 hl2 emptyEnv
          m.sp.actionObsForm hactObs).symm

/-! ### Section 11: Reduced quotient, `Certificate`, `ConstrainedCertificate`, & unrestricted lifting -/

abbrev ValidState := { st : RawState (V := V) (sizes := sizes) (A := A) // m.validState st }

def validConcrete : System m.ValidState :=
  ChooseSymPrelude.restrictSystem m.rawConcrete m.validState

def validConstrained : ConstrainedSystem m.ValidState :=
  ChooseSymPrelude.restrictConstrained m.rawConstrained m.validState

def Orbit (s t : m.ValidState) : Prop :=
  SubgroupOrbit consts (m.viewState s.val) (m.viewState t.val)

def viewSetoid : Setoid m.ValidState where
  r := m.Orbit
  iseqv := {
    refl := fun s => ⟨GroupPerm.identity, (constSubgroup consts).mem_identity, renameState_identity _⟩
    symm := by
      rintro s t ⟨p, hp, hpeq⟩
      refine ⟨p.inverse, (constSubgroup consts).mem_inverse p hp, ?_⟩
      rw [← hpeq, renameState_inverse]
    trans := by
      rintro s t u ⟨p, hp, hpeq⟩ ⟨q, hq, hqeq⟩
      refine ⟨p.then q, (constSubgroup consts).mem_then p q hp hq, ?_⟩
      rw [renameState_then, hpeq, hqeq] }

def project (s : m.ValidState) : Quotient m.viewSetoid :=
  Quotient.mk m.viewSetoid s

theorem orbit_key_equivalent (s t : m.ValidState) :
    m.project s = m.project t ↔ m.Orbit s t :=
  ⟨Quotient.exact, fun h => Quotient.sound (show m.viewSetoid.r s t from h)⟩

theorem statePred_orbit {s1 s2 : m.ValidState} (horb : m.Orbit s1 s2) :
    (m.validConcrete.safe s1 ↔ m.validConcrete.safe s2) ∧
    (m.validConstrained.initSafe s1 ↔ m.validConstrained.initSafe s2) ∧
    (m.validConstrained.constraint s1 ↔ m.validConstrained.constraint s2) := by
  rcases horb with ⟨p, hfix, hviewP⟩
  let s1p := renameState p s1.val
  have hviewEq : m.viewState s1p = m.viewState s2.val := by
    rw [m.viewState_rename p s1.val]; exact hviewP
  have hv1 := s1.property
  have hv2 := s2.property
  have htr := m.statePred_viewEq
    (m.tblTotal_rename s1.val hv1.1.1 p) hv2.1.1
    (m.lastValid_rename s1.val hv1.1.2.2.2.2.2.1 p) hv2.1.2.2.2.2.2.1
    (m.lastEmptyIff_rename s1.val hv1.2 p) hv2.2
    (fun ho => m.witnessSound_rename s1.val (hv1.1.2.2.2.2.2.2.1 ho) p)
    (fun ho => m.witnessComplete_rename s1.val (hv1.1.2.2.2.2.2.2.2 ho) p)
    hv2.1.2.2.2.2.2.2.1 hv2.1.2.2.2.2.2.2.2 hviewEq
  have hsafeR : m.rawConcrete.safe s1p ↔ m.rawConcrete.safe s1.val :=
    m.evalForm_liftS_rename hfix s1.val s1.val emptyEnv m.sp.obsForm
  have hinitR : m.rawConstrained.initSafe s1p ↔ m.rawConstrained.initSafe s1.val :=
    m.evalForm_liftS_rename hfix s1.val s1.val emptyEnv m.sp.initObsForm
  have hconsR : m.rawConstrained.constraint s1p ↔ m.rawConstrained.constraint s1.val :=
    m.evalForm_liftS_rename hfix s1.val s1.val emptyEnv m.sp.constraintForm
  exact ⟨hsafeR.symm.trans htr.1, hinitR.symm.trans htr.2.1, hconsR.symm.trans htr.2.2⟩

theorem step_orbit_sim {s1 s2 t1 : m.ValidState}
    (horb : m.Orbit s1 s2) (hnext : m.validConcrete.next s1 t1) :
    ∃ t2 : m.ValidState,
      m.validConcrete.next s2 t2 ∧
      m.project t2 = m.project t1 ∧
      (m.validConstrained.actionConstraint s2 t2 ↔ m.validConstrained.actionConstraint s1 t1) ∧
      (m.validConstrained.actionSafe s2 t2 ↔ m.validConstrained.actionSafe s1 t1) := by
  rcases horb with ⟨p, hfix, hviewP⟩
  rcases hnext with ⟨br, hbrMem, hrel⟩
  obtain ⟨p', hfix', hp's, hrelP⟩ := m.StepBranchRel_sim s1.val t1.val br s1.property.1 hrel hfix
  let s1p := renameState p s1.val
  let t1p := renameState p' t1.val
  have hviewEq : m.viewState s1p = m.viewState s2.val := by
    rw [m.viewState_rename p s1.val]; exact hviewP
  have hv1 := s1.property
  have hv2 := s2.property
  obtain ⟨t2raw, hrel2, hviewT, hac2, has2⟩ := m.StepBranchRel_view_transfer
    (m.tblTotal_rename s1.val hv1.1.1 p) hv2.1.1
    (m.lastValid_rename s1.val hv1.1.2.2.2.2.2.1 p) hv2.1.2.2.2.2.2.1
    (m.lastEmptyIff_rename s1.val hv1.2 p) hv2.2
    (fun ho => m.witnessSound_rename s1.val (hv1.1.2.2.2.2.2.2.1 ho) p)
    (fun ho => m.witnessComplete_rename s1.val (hv1.1.2.2.2.2.2.2.2 ho) p)
    hv2.1.2.2.2.2.2.2.1 hv2.1.2.2.2.2.2.2.2 hviewEq hbrMem hrelP
  have hnext2 : m.rawConcrete.next s2.val t2raw := ⟨br, hbrMem, hrel2⟩
  let t2 : m.ValidState := ⟨t2raw, m.next_validState s2.val t2raw s2.property hnext2⟩
  have hprojT : m.project t2 = m.project t1 := by
    apply (m.orbit_key_equivalent t2 t1).mpr
    refine ⟨p'.inverse, (constSubgroup consts).mem_inverse p' hfix', ?_⟩
    change renameState p'.inverse (m.viewState t2raw) = m.viewState t1.val
    rw [hviewT, m.viewState_rename p' t1.val, renameState_inverse]
  have hacR : m.rawConstrained.actionConstraint s1p t1p ↔ m.rawConstrained.actionConstraint s1.val t1.val := by
    change evalForm m.sem.ops (m.liftS (renameState p s1.val)) (m.liftS (renameState p' t1.val)) emptyEnv _ ↔ _
    rw [← hp's]
    exact m.evalForm_liftS_rename hfix' s1.val t1.val emptyEnv m.sp.actionConstraintForm
  have hasR : m.rawConstrained.actionSafe s1p t1p ↔ m.rawConstrained.actionSafe s1.val t1.val := by
    change evalForm m.sem.ops (m.liftS (renameState p s1.val)) (m.liftS (renameState p' t1.val)) emptyEnv _ ↔ _
    rw [← hp's]
    exact m.evalForm_liftS_rename hfix' s1.val t1.val emptyEnv m.sp.actionObsForm
  exact ⟨t2, hnext2, hprojT, hac2.trans hacR, has2.trans hasR⟩

def reduced : System (Quotient m.viewSetoid) where
  initial q := ∃ a : m.ValidState, m.validConcrete.initial a ∧ m.project a = q
  next q r := ∃ a b : m.ValidState, m.project a = q ∧ m.validConcrete.next a b ∧ m.project b = r
  safe q := Quotient.liftOn q m.validConcrete.safe (fun _ _ h => propext (m.statePred_orbit h).1)

theorem certificate : Certificate m.validConcrete m.reduced m.project := by
  constructor
  · intro q; exact Iff.rfl
  · intro a q
    constructor
    · rintro ⟨x, b, hx, hn, hb⟩
      obtain ⟨t, ht, hpt, _, _⟩ := m.step_orbit_sim ((m.orbit_key_equivalent x a).mp hx) hn
      exact ⟨t, ht, hpt.trans hb⟩
    · rintro ⟨b, hn, hb⟩
      exact ⟨a, b, rfl, hn, hb⟩
  · intro a; exact Iff.rfl

def constrainedReduced : ConstrainedSystem (Quotient m.viewSetoid) where
  toSystem := m.reduced
  initSafe q := Quotient.liftOn q m.validConstrained.initSafe
    (fun _ _ h => propext (m.statePred_orbit h).2.1)
  constraint q := Quotient.liftOn q m.validConstrained.constraint
    (fun _ _ h => propext (m.statePred_orbit h).2.2)
  actionConstraint q r := ∃ a b : m.ValidState,
    m.project a = q ∧ m.validConcrete.next a b ∧ m.validConstrained.actionConstraint a b ∧ m.project b = r
  actionSafe q r := ∀ a b : m.ValidState,
    m.project a = q → m.project b = r → m.validConcrete.next a b → m.validConstrained.actionSafe a b

theorem constrained_certificate :
    ConstrainedCertificate m.validConstrained m.constrainedReduced m.project := by
  refine ⟨m.certificate.initial, m.certificate.next, m.certificate.observe,
    fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_⟩
  · intro a q
    constructor
    · rintro ⟨_, hc, x, y, hx, hxy, hac, hy⟩
      obtain ⟨b, hnext, hpb, hacIff, _⟩ := m.step_orbit_sim ((m.orbit_key_equivalent x a).mp hx) hxy
      have hqb : m.project b = q := hpb.trans hy
      have hcb : m.validConstrained.constraint b := by
        change m.constrainedReduced.constraint (m.project b)
        rw [hqb]
        exact hc
      exact ⟨b, hnext, hcb, hacIff.mpr hac, hqb⟩
    · rintro ⟨b, hn, hc, hac, rfl⟩
      exact ⟨⟨a, b, rfl, hn, rfl⟩, hc, ⟨a, b, rfl, hn, hac, rfl⟩⟩
  · intro a q
    constructor
    · intro h _ x y hx hy hxy
      obtain ⟨b, hnext, hpb, _, hasIff⟩ := m.step_orbit_sim ((m.orbit_key_equivalent x a).mp hx) hxy
      exact hasIff.mp (h b hnext (hpb.trans hy))
    · intro h b hab hqb
      exact h ⟨a, b, rfl, hab, hqb⟩ a b rfl hqb hab

theorem inductive_invariant_full (st : RawState (V := V) (sizes := sizes) (A := A))
    (hr : Reachable m.rawConcrete st) : m.validState st :=
  ChooseSymPrelude.inductive_invariant_of m.initial_validState m.next_validState st hr

theorem inductive_invariant (st : RawState (V := V) (sizes := sizes) (A := A))
    (hr : Reachable m.rawConcrete st) : m.valid st :=
  (m.inductive_invariant_full st hr).1

theorem reachable_validConcrete_iff (s : m.ValidState) :
    Reachable m.validConcrete s ↔ Reachable m.rawConcrete s.val :=
  ChooseSymPrelude.reachable_restrictSystem_iff m.initial_validState m.next_validState s

theorem raw_safety_iff :
    (∀ st : RawState (V := V) (sizes := sizes) (A := A), Reachable m.rawConcrete st → m.rawConcrete.safe st) ↔
    (∀ s : m.ValidState, Reachable m.validConcrete s → m.validConcrete.safe s) :=
  ChooseSymPrelude.raw_safety_restrictSystem_iff m.initial_validState m.next_validState

theorem optimization_correct :
    (∀ st : RawState (V := V) (sizes := sizes) (A := A), Reachable m.rawConcrete st → m.rawConcrete.safe st) ↔
    (∀ a, Reachable m.reduced a → m.reduced.safe a) :=
  m.raw_safety_iff.trans (safety_iff m.certificate)

theorem specification_correct :
    (∀ st : RawState (V := V) (sizes := sizes) (A := A), Reachable (withStuttering m.rawConcrete) st → m.rawConcrete.safe st) ↔
    (∀ a, Reachable (withStuttering m.reduced) a → m.reduced.safe a) := by
  simpa only [stuttering_reachable_iff] using m.optimization_correct

theorem counterexample_lifts {a} (ha : Reachable m.reduced a) (bad : ¬ m.reduced.safe a) :
    ∃ s : m.ValidState, Reachable m.rawConcrete s.val ∧ m.project s = a ∧ ¬ m.rawConcrete.safe s.val := by
  obtain ⟨s, hs, hp, hbad⟩ := certificate_counterexample_lifts m.certificate ha bad
  exact ⟨s, (m.reachable_validConcrete_iff s).mp hs, hp, hbad⟩

theorem deadlock_preserved (s : m.ValidState) :
    (¬ ∃ t : RawState (V := V) (sizes := sizes) (A := A), m.rawConcrete.next s.val t) ↔
    (¬ ∃ a, m.reduced.next (m.project s) a) :=
  ⟨fun hno => (certificate_deadlock_preserved m.certificate s).mp (fun ⟨t, ht⟩ => hno ⟨t.val, ht⟩),
   fun hno ⟨t, ht⟩ => (certificate_deadlock_preserved m.certificate s).mpr hno ⟨⟨t, m.next_validState s.val t s.property ht⟩, ht⟩⟩

theorem admitted_validConstrained_iff (s : m.ValidState) :
    AdmittedReachable m.validConstrained s ↔ AdmittedReachable m.rawConstrained s.val :=
  ChooseSymPrelude.admitted_restrictConstrained_iff m.initial_validState m.next_validState s

theorem raw_constrained_safety_iff :
    ConstrainedSafe m.rawConstrained ↔ ConstrainedSafe m.validConstrained :=
  ChooseSymPrelude.raw_constrained_safety_restrictConstrained_iff m.initial_validState m.next_validState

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
    (∃ s : RawState (V := V) (sizes := sizes) (A := A), AdmittedReachable m.rawConstrained s ∧ ¬ ∃ t : RawState (V := V) (sizes := sizes) (A := A), m.rawConstrained.next s t) ↔
    (∃ a, AdmittedReachable m.constrainedReduced a ∧ ¬ ∃ b, m.constrainedReduced.next a b) :=
  (ChooseSymPrelude.admitted_deadlock_restrict_iff m.initial_validState m.next_validState).trans
    (constrained_deadlock_iff m.constrained_certificate)


theorem viewOrbit_rename {p : GroupPerm sizes} (hfix : fixesConsts consts p = true)
    (s : RawState (V := V) (sizes := sizes) (A := A)) :
    SubgroupOrbit consts (m.viewState s) (m.viewState (renameState p s)) :=
  ⟨p, hfix, (m.viewState_rename p s).symm⟩

end Model
end
end TlxOptimization.FreshAllocSymRule

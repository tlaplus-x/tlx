/- Constant-stabilizing permutation subgroup rule IR built on top of
`EquivSymCertificate.lean` and `OrbitQuotient.lean`.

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
under identity, composition, and inverse via `EquivRule.rawEqb`, subgroup
orbits reuse `EquivRule.OrbitQuotient` directly over `Rules.lean` with standard
axioms only. Finally, concrete runtime generators `gens : List (FinPerm sizes)`
are checked decidably via `generatorsValid consts gens = true` and proved to
generate a subgroup of the certified stabilizer. -/
set_option autoImplicit false
namespace TlxOptimization.SubgroupSymRule
open TlxOptimization EquivRule

/-- Closed constant atoms: either a sequence index (`nat`) or an interned
key-free atom ID (`id`) interpreted by `AtomOps.atomVal`. Separating `nat` from
`id` keeps `EquivRule.ValEq` sound under every `AtomOps A` interpretation. -/
inductive ConstAtom where
  | nat (n : Nat)
  | id (id : Nat)
  deriving DecidableEq

instance : HasNatAtom ConstAtom where
  natAtom := ConstAtom.nat
  natAtom_inj _ _ h := ConstAtom.nat.inj h

def ConstAtom.eval {A : Type} [HasNatAtom A] (ops : AtomOps A) : ConstAtom → A
  | .nat n => HasNatAtom.natAtom n
  | .id n => ops.atomVal n

abbrev ConstVal {d : Nat} (sizes : Fin d → Nat) := RawVal (Key sizes) ConstAtom

def fixesConsts {d : Nat} {sizes : Fin d → Nat} (consts : List (ConstVal sizes)) (p : GroupPerm sizes) : Bool :=
  consts.all (fun c => rawEqb (renameRaw p c) c)

theorem fixesConsts_identity {d : Nat} {sizes : Fin d → Nat} (consts : List (ConstVal sizes)) :
    fixesConsts consts GroupPerm.identity = true := by
  simp only [fixesConsts, List.all_eq_true]
  intro c _
  rw [renameRaw_identity]
  exact rawEqb_refl c

theorem fixesConsts_then {d : Nat} {sizes : Fin d → Nat} (consts : List (ConstVal sizes))
    (p q : GroupPerm sizes) (hp : fixesConsts consts p = true) (hq : fixesConsts consts q = true) :
    fixesConsts consts (p.then q) = true := by
  simp only [fixesConsts, List.all_eq_true] at hp hq ⊢
  intro c hc
  rw [renameRaw_then]
  have h1 : rawEqb (renameRaw q (renameRaw p c)) (renameRaw q c) = true := by
    rw [rawEqb_rename]
    exact hp c hc
  exact rawEqb_trans h1 (hq c hc)

theorem fixesConsts_inverse {d : Nat} {sizes : Fin d → Nat} (consts : List (ConstVal sizes))
    (p : GroupPerm sizes) (hp : fixesConsts consts p = true) :
    fixesConsts consts p.inverse = true := by
  simp only [fixesConsts, List.all_eq_true] at hp ⊢
  intro c hc
  have h1 : rawEqb (renameRaw p.inverse (renameRaw p c)) (renameRaw p.inverse c) = true := by
    rw [rawEqb_rename]
    exact hp c hc
  rw [renameRaw_inverse] at h1
  exact rawEqb_symm h1

def constSubgroup {d : Nat} {sizes : Fin d → Nat} (consts : List (ConstVal sizes)) : PermSubgroup sizes where
  mem p := fixesConsts consts p = true
  mem_identity := fixesConsts_identity consts
  mem_then := fixesConsts_then consts
  mem_inverse := fixesConsts_inverse consts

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

def FinPerm.fixesConsts {d : Nat} {sizes : Fin d → Nat} (consts : List (ConstVal sizes)) (fp : FinPerm sizes) : Bool :=
  if h : fp.isValid = true then
    SubgroupSymRule.fixesConsts consts (fp.toGroupPerm h)
  else
    false

def generatorsValid {d : Nat} {sizes : Fin d → Nat} (consts : List (ConstVal sizes)) (gens : List (FinPerm sizes)) : Bool :=
  gens.all (fun fp => fp.isValid && fp.fixesConsts consts)

theorem FinPerm.fixesConsts_eq {d : Nat} {sizes : Fin d → Nat} (consts : List (ConstVal sizes))
    (fp : FinPerm sizes) (h : fp.isValid = true) :
    fp.fixesConsts consts = SubgroupSymRule.fixesConsts consts (fp.toGroupPerm h) := by
  simp only [FinPerm.fixesConsts, h, ↓reduceDIte]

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

/-- Exact subgroup of `GroupPerm sizes` generated by the supplied finite
permutation tables `gens` (closed under identity, valid generators,
composition, and inverse). -/
inductive GeneratedMem {d : Nat} {sizes : Fin d → Nat} (gens : List (FinPerm sizes)) :
    GroupPerm sizes → Prop where
  | identity : GeneratedMem gens GroupPerm.identity
  | gen (fp : FinPerm sizes) (hmem : fp ∈ gens) (hvalid : fp.isValid = true) :
      GeneratedMem gens (fp.toGroupPerm hvalid)
  | comp {p q : GroupPerm sizes} :
      GeneratedMem gens p → GeneratedMem gens q → GeneratedMem gens (p.then q)
  | inverse {p : GroupPerm sizes} :
      GeneratedMem gens p → GeneratedMem gens p.inverse

def generatedSubgroup {d : Nat} {sizes : Fin d → Nat} (gens : List (FinPerm sizes)) :
    PermSubgroup sizes where
  mem := GeneratedMem gens
  mem_identity := .identity
  mem_then _ _ hp hq := .comp hp hq
  mem_inverse _ hp := .inverse hp

theorem generatedMem_fixesConsts {d : Nat} {sizes : Fin d → Nat}
    {consts : List (ConstVal sizes)} {gens : List (FinPerm sizes)}
    (hgens : generatorsValid consts gens = true)
    {p : GroupPerm sizes} (hp : GeneratedMem gens p) :
    fixesConsts consts p = true := by
  induction hp with
  | identity => exact fixesConsts_identity consts
  | gen fp hmem hvalid =>
      have hall := (List.all_eq_true.mp hgens) fp hmem
      have hfix := (Bool.and_eq_true _ _ |>.mp hall).2
      rwa [FinPerm.fixesConsts_eq consts fp hvalid] at hfix
  | comp _ _ ihp ihq => exact fixesConsts_then consts _ _ ihp ihq
  | inverse _ ih => exact fixesConsts_inverse consts _ ih

theorem generated_word_in_generatedSubgroup {d : Nat} {sizes : Fin d → Nat}
    {consts : List (ConstVal sizes)} {gens : List (FinPerm sizes)}
    (hgens : generatorsValid consts gens = true) :
    ∀ (word : List (FinPerm sizes)), (∀ fp ∈ word, fp ∈ gens) →
      ∃ p : GroupPerm sizes, GeneratedMem gens p ∧
        (∀ k, p.toFun k = word.foldl (fun acc fp => fp.apply acc) k)
  | [], _ => ⟨GroupPerm.identity, .identity, fun ⟨_, _⟩ => rfl⟩
  | fp :: rest, hmem => by
      have hfp_mem : fp ∈ gens := hmem fp (List.mem_cons_self ..)
      have hfp_all := (List.all_eq_true.mp hgens) fp hfp_mem
      have hvalid : fp.isValid = true := (Bool.and_eq_true _ _ |>.mp hfp_all).1
      obtain ⟨q, hq_mem, hq_fun⟩ :=
        generated_word_in_generatedSubgroup hgens rest (fun g hg => hmem g (List.mem_cons_of_mem _ hg))
      refine ⟨(fp.toGroupPerm hvalid).then q, .comp (.gen fp hfp_mem hvalid) hq_mem, fun k => ?_⟩
      cases k with
      | mk g i =>
          simp only [List.foldl_cons]
          exact hq_fun (fp.apply ⟨g, i⟩)

def FinPerm.eqb {d : Nat} {sizes : Fin d → Nat} (a b : FinPerm sizes) : Bool :=
  (List.finRange d).all fun g =>
    (List.finRange (sizes g)).all fun i =>
      decide (a.toFun g i = b.toFun g i)

def FinPerm.identity {d : Nat} {sizes : Fin d → Nat} : FinPerm sizes where
  toFun _ i := i
  invFun _ i := i

def FinPerm.then {d : Nat} {sizes : Fin d → Nat} (a b : FinPerm sizes) : FinPerm sizes where
  toFun g i := b.toFun g (a.toFun g i)
  invFun g i := a.invFun g (b.invFun g i)

def FinPerm.inverse {d : Nat} {sizes : Fin d → Nat} (a : FinPerm sizes) : FinPerm sizes where
  toFun := a.invFun
  invFun := a.toFun

/-- Decidable check that `elems` is a valid finite group of permutations
containing `identity` and all `gens`, closed under composition and inverse. -/
def isClosedGroup {d : Nat} {sizes : Fin d → Nat}
    (gens elems : List (FinPerm sizes)) : Bool :=
  elems.all FinPerm.isValid &&
  elems.any (FinPerm.eqb FinPerm.identity) &&
  gens.all (fun g => elems.any (FinPerm.eqb g)) &&
  elems.all (fun a => elems.all (fun b => elems.any (FinPerm.eqb (a.then b)))) &&
  elems.all (fun a => elems.any (FinPerm.eqb a.inverse))

theorem FinPerm.eqb_sound {d : Nat} {sizes : Fin d → Nat} {a b : FinPerm sizes}
    (h : FinPerm.eqb a b = true) (g : Fin d) (i : Fin (sizes g)) :
    a.toFun g i = b.toFun g i := by
  have hg := (List.all_eq_true.mp h) g (List.mem_finRange g)
  have hi := (List.all_eq_true.mp hg) i (List.mem_finRange i)
  exact of_decide_eq_true hi

theorem generatedMem_in_closedGroup {d : Nat} {sizes : Fin d → Nat}
    {gens elems : List (FinPerm sizes)}
    (hclosed : isClosedGroup gens elems = true)
    {p : GroupPerm sizes} (hp : GeneratedMem gens p) :
    ∃ (e : FinPerm sizes), e ∈ elems ∧ ∃ (hv : e.isValid = true), p = e.toGroupPerm hv := by
  have h1 := Bool.and_eq_true _ _ |>.mp hclosed
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have h3 := Bool.and_eq_true _ _ |>.mp h2.1
  have h4 := Bool.and_eq_true _ _ |>.mp h3.1
  have hall_valid : elems.all FinPerm.isValid = true := h4.1
  have hid : elems.any (FinPerm.eqb FinPerm.identity) = true := h4.2
  have hgens_in : gens.all (fun g => elems.any (FinPerm.eqb g)) = true := h3.2
  have hcomp : elems.all (fun a => elems.all (fun b => elems.any (FinPerm.eqb (a.then b)))) = true := h2.2
  have hinv : elems.all (fun a => elems.any (FinPerm.eqb a.inverse)) = true := h1.2
  induction hp with
  | identity =>
      obtain ⟨e, he, heq⟩ := List.any_eq_true.mp hid
      have hv : e.isValid = true := (List.all_eq_true.mp hall_valid) e he
      exact ⟨e, he, hv, GroupPerm.ext fun g i => FinPerm.eqb_sound heq g i⟩
  | gen fp hmem hvalid =>
      obtain ⟨e, he, heq⟩ := List.any_eq_true.mp ((List.all_eq_true.mp hgens_in) fp hmem)
      have hv : e.isValid = true := (List.all_eq_true.mp hall_valid) e he
      exact ⟨e, he, hv, GroupPerm.ext fun g i => FinPerm.eqb_sound heq g i⟩
  | comp _ _ ihp ihq =>
      obtain ⟨e1, he1, hv1, rfl⟩ := ihp
      obtain ⟨e2, he2, hv2, rfl⟩ := ihq
      have h12 := (List.all_eq_true.mp ((List.all_eq_true.mp hcomp) e1 he1)) e2 he2
      obtain ⟨e3, he3, heq⟩ := List.any_eq_true.mp h12
      have hv3 : e3.isValid = true := (List.all_eq_true.mp hall_valid) e3 he3
      exact ⟨e3, he3, hv3, GroupPerm.ext fun g i => FinPerm.eqb_sound heq g i⟩
  | inverse _ ih =>
      obtain ⟨e, he, hv, rfl⟩ := ih
      obtain ⟨e', he', heq⟩ := List.any_eq_true.mp ((List.all_eq_true.mp hinv) e he)
      have hv' : e'.isValid = true := (List.all_eq_true.mp hall_valid) e' he'
      exact ⟨e', he', hv', GroupPerm.ext fun g i => FinPerm.eqb_sound heq g i⟩

noncomputable section

def ConstVal.toVal {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] (ops : AtomOps A)
    (c : ConstVal sizes) : Val sizes A :=
  mkVal (mapAtomRaw (ConstAtom.eval ops) c)

theorem ConstVal.toVal_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (ops : AtomOps A) (c : ConstVal sizes) :
    ConstVal.toVal ops (renameRaw p c) = renameVal p (ConstVal.toVal ops c) := by
  unfold ConstVal.toVal
  rw [renameVal_mk, mapAtomRaw_rename]

theorem constEqb_sound {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] (ops : AtomOps A)
    {x y : ConstVal sizes} (h : rawEqb x y = true) :
    ConstVal.toVal ops x = ConstVal.toVal ops y :=
  Quotient.sound (ValEq.mapAtom (ConstAtom.eval ops) (fun _ => rfl) ((rawEqb_iff_ValEq x y).mp h))

theorem fixesConsts_toVal {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) {consts : List (ConstVal sizes)} {p : GroupPerm sizes}
    (hfix : fixesConsts consts p = true) {c : ConstVal sizes} (hc : c ∈ consts) :
    renameVal p (ConstVal.toVal ops c) = ConstVal.toVal ops c := by
  rw [← ConstVal.toVal_rename]
  exact constEqb_sound ops ((List.all_eq_true.mp hfix) c hc)

def liftState {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (consts : List (ConstVal sizes)) (ops : AtomOps A) (s : State V sizes A) :
    State (V ⊕ Fin consts.length) sizes A
  | .inl v => s v
  | .inr i => ConstVal.toVal ops (consts[i])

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
  ∃ p : GroupPerm sizes, (constSubgroup consts).mem p ∧ renameState p s = t

/-- Orbit relation for the exact subgroup `⟨gens⟩` generated by `gens`. -/
def GeneratedOrbit {V : Type} {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (gens : List (FinPerm sizes)) (s t : State V sizes A) : Prop :=
  ∃ p : GroupPerm sizes, GeneratedMem gens p ∧ renameState p s = t

/-- Finite orbit cover of `c₀` under `⟨gens⟩` constructed directly from a
closed group table list `elems` (`length = elems.length`). -/
def closedGroupOrbitCover {V : Type} {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (elems : List (FinPerm sizes)) (hvalid : elems.all FinPerm.isValid = true)
    (c₀ : State V sizes A) : List (State V sizes A) :=
  elems.attach.map fun ⟨e, he⟩ => renameState (e.toGroupPerm (List.all_eq_true.mp hvalid e he)) c₀

theorem closedGroupOrbitCover_length {V : Type} {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (elems : List (FinPerm sizes)) (hvalid : elems.all FinPerm.isValid = true)
    (c₀ : State V sizes A) :
    (closedGroupOrbitCover elems hvalid c₀).length = elems.length := by
  simp only [closedGroupOrbitCover, List.length_map, List.length_attach]

theorem closedGroupOrbitCover_covers {V : Type} {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {gens elems : List (FinPerm sizes)} (hclosed : isClosedGroup gens elems = true)
    (hvalid : elems.all FinPerm.isValid = true)
    (c₀ s' : State V sizes A) (horb : GeneratedOrbit gens c₀ s') :
    s' ∈ closedGroupOrbitCover elems hvalid c₀ := by
  rcases horb with ⟨p, hp, rfl⟩
  obtain ⟨e, he, _, rfl⟩ := generatedMem_in_closedGroup hclosed hp
  simp only [closedGroupOrbitCover, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  exact ⟨e, he, rfl⟩

def subgroupOrbits (V : Type) {d : Nat} (sizes : Fin d → Nat) (A : Type) [HasNatAtom A]
    (consts : List (ConstVal sizes)) : Setoid (State V sizes A) where
  r := SubgroupOrbit consts
  iseqv := {
    refl := fun s => ⟨GroupPerm.identity, (constSubgroup consts).mem_identity, renameState_identity s⟩
    symm := by
      rintro s t ⟨p, hp, rfl⟩
      exact ⟨p.inverse, (constSubgroup consts).mem_inverse p hp, renameState_inverse p s⟩
    trans := by
      rintro s t u ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
      exact ⟨p.then q, (constSubgroup consts).mem_then p q hp hq, renameState_then p q s⟩ }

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

def constrainedConcrete : ConstrainedSystem (State V sizes A) where
  toSystem := m.concrete
  initSafe s := evalForm m.ops (liftState consts m.ops s) (liftState consts m.ops s) emptyEnv m.initObsForm
  constraint s := evalForm m.ops (liftState consts m.ops s) (liftState consts m.ops s) emptyEnv m.constraintForm
  actionConstraint s t := evalForm m.ops (liftState consts m.ops s) (liftState consts m.ops t) emptyEnv m.actionConstraintForm
  actionSafe s t := evalForm m.ops (liftState consts m.ops s) (liftState consts m.ops t) emptyEnv m.actionObsForm

private theorem evalForm_subgroup_rename {p : GroupPerm sizes} (hp : fixesConsts consts p = true)
    (s t : State V sizes A) (f : Form d (V ⊕ Fin consts.length)) :
    evalForm m.ops (liftState consts m.ops (renameState p s)) (liftState consts m.ops (renameState p t)) emptyEnv f ↔
      evalForm m.ops (liftState consts m.ops s) (liftState consts m.ops t) emptyEnv f := by
  rw [liftState_rename m.ops hp s, liftState_rename m.ops hp t]
  have h := evalForm_equivariant p m.ops (liftState consts m.ops s) (liftState consts m.ops t) emptyEnv f
  rwa [renameEnv_empty] at h

def orbitQuotient : OrbitQuotient sizes (State V sizes A) where
  subgroup := constSubgroup consts
  system := m.constrainedConcrete
  rename := renameState
  rename_identity := renameState_identity
  rename_then := renameState_then
  rename_inverse := renameState_inverse
  next_rename := fun _ hp s t h => (m.evalForm_subgroup_rename hp s t m.nextForm).mpr h
  safe_rename := fun _ hp s => m.evalForm_subgroup_rename hp s s m.obsForm
  initSafe_rename := fun _ hp s => m.evalForm_subgroup_rename hp s s m.initObsForm
  constraint_rename := fun _ hp s => m.evalForm_subgroup_rename hp s s m.constraintForm
  actionConstraint_rename := fun _ hp s t => m.evalForm_subgroup_rename hp s t m.actionConstraintForm
  actionSafe_rename := fun _ hp s t => m.evalForm_subgroup_rename hp s t m.actionObsForm

/-- Orbit quotient restricted to the exact subgroup `⟨gens⟩` generated by
validated generator tables `gens` (rather than the full constant stabilizer). -/
def generatedOrbitQuotient (gens : List (FinPerm sizes))
    (hgens : generatorsValid consts gens = true) : OrbitQuotient sizes (State V sizes A) where
  subgroup := generatedSubgroup gens
  system := m.constrainedConcrete
  rename := renameState
  rename_identity := renameState_identity
  rename_then := renameState_then
  rename_inverse := renameState_inverse
  next_rename := fun _ hp s t h => (m.evalForm_subgroup_rename (generatedMem_fixesConsts hgens hp) s t m.nextForm).mpr h
  safe_rename := fun _ hp s => m.evalForm_subgroup_rename (generatedMem_fixesConsts hgens hp) s s m.obsForm
  initSafe_rename := fun _ hp s => m.evalForm_subgroup_rename (generatedMem_fixesConsts hgens hp) s s m.initObsForm
  constraint_rename := fun _ hp s => m.evalForm_subgroup_rename (generatedMem_fixesConsts hgens hp) s s m.constraintForm
  actionConstraint_rename := fun _ hp s t =>
    m.evalForm_subgroup_rename (generatedMem_fixesConsts hgens hp) s t m.actionConstraintForm
  actionSafe_rename := fun _ hp s t =>
    m.evalForm_subgroup_rename (generatedMem_fixesConsts hgens hp) s t m.actionObsForm

def reduced : System (Quotient (subgroupOrbits V sizes A consts)) :=
  m.orbitQuotient.reduced

theorem certificate : Certificate m.concrete m.reduced (project consts) :=
  m.orbitQuotient.symmetry_certificate

theorem optimization_correct :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ a, Reachable m.reduced a → m.reduced.safe a) :=
  m.orbitQuotient.optimization_correct

theorem specification_correct :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ a, Reachable (withStuttering m.reduced) a → m.reduced.safe a) :=
  m.orbitQuotient.specification_correct

theorem counterexample_lifts {a} (ha : Reachable m.reduced a) (bad : ¬ m.reduced.safe a) :
    ∃ s, Reachable m.concrete s ∧ project consts s = a ∧ ¬ m.concrete.safe s :=
  m.orbitQuotient.counterexample_lifts ha bad

theorem deadlock_preserved (s : State V sizes A) :
    (¬ ∃ t, m.concrete.next s t) ↔ (¬ ∃ a, m.reduced.next (project consts s) a) :=
  m.orbitQuotient.deadlock_preserved s

theorem orbit_key_equivalent (s t : State V sizes A) :
    project consts s = project consts t ↔ SubgroupOrbit consts s t :=
  ⟨Quotient.exact, fun h => Quotient.sound (show (subgroupOrbits V sizes A consts).r s t from h)⟩

def constrainedReduced : ConstrainedSystem (Quotient (subgroupOrbits V sizes A consts)) :=
  m.orbitQuotient.constrainedReduced

theorem constrained_certificate :
    ConstrainedCertificate m.constrainedConcrete m.constrainedReduced (project consts) :=
  m.orbitQuotient.symmetry_constrained_certificate

end Model

end

mutual
def constValSort {d : Nat} {sizes : Fin d → Nat} (groupIsInt : Fin d → Bool) : ConstVal sizes → SortTy d
  | .err => .top
  | .atom (.id id) => .atomLit id
  | .atom (.nat _) => .anyKeyFree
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
  | (.atom (.id fid), v) :: ps =>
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

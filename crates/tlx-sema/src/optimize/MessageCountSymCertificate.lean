/- Certified composition of Konnov–Widder sender-anonymous message-counting
(`MessageCountCertificate.lean`) with generic recursive equivariant symmetry
(`EquivSymCertificate.lean`, `OrbitQuotient.lean`, `TemporalSymCertificate.lean`)
over one shared concrete source model via `TlxOptimization.compose`,
`TlxOptimization.composeConstrained`, and two-stage temporal lasso lifting.

Core non-buffer variables `C` are `EquivRule.State (Fin CoreCount) sizes A`;
the buffer variable `R` maps indices `Idx` to finite subsets of `Elem = Tag × Ident`
subset-bounded by the equivariant pool `poolExpr`. The projected bucket-count
map `K : Idx → Tag → Nat` encodes equivariantly into `Val sizes A` as a nested
TLA+ function `[i ∈ Idx ↦ [t₀ ∈ D₀ ↦ ... K i (t₀, ...) ...]]`, so all lowered
guards, observations, constraints, temporal atoms, and fairness obligations
reuse `EquivRule.evalForm_equivariant` with zero unproved bridge premises. -/
set_option autoImplicit false
namespace TlxOptimization.MessageCountSymRule
open TlxOptimization PipelineRule MessageCountRule EquivRule TemporalSymRule
noncomputable section

/-- A finite `G`-equivariant domain with a duplicate-free enumeration and an
equivariant `RawVal` encoding. -/
structure SymDomain {d : Nat} (sizes : Fin d → Nat) (A : Type) [HasNatAtom A] where
  Dom : Type
  decEq : DecidableEq Dom
  all : List Dom
  all_nodup : all.Nodup
  all_complete : ∀ x : Dom, x ∈ all
  rename : GroupPerm sizes → Dom → Dom
  rename_identity : ∀ x, rename GroupPerm.identity x = x
  rename_then : ∀ p q x, rename (p.then q) x = rename q (rename p x)
  rename_inverse : ∀ p x, rename p.inverse (rename p x) = x
  rawOf : Dom → RawVal (Key sizes) A
  rawOf_rename : ∀ p x, renameRaw p (rawOf x) = rawOf (rename p x)

attribute [instance] SymDomain.decEq

theorem SymDomain.rename_right {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (D : SymDomain sizes A) (p : GroupPerm sizes) (x : D.Dom) :
    D.rename p (D.rename p.inverse x) = x := by
  have h := D.rename_inverse p.inverse x
  have hp : p.inverse.inverse = p := by funext g; rfl
  rw [hp] at h
  exact h

theorem SymDomain.rename_inj {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (D : SymDomain sizes A) (p : GroupPerm sizes) {x y : D.Dom}
    (h : D.rename p x = D.rename p y) : x = y := by
  have h1 := congrArg (D.rename p.inverse) h
  rwa [D.rename_inverse p x, D.rename_inverse p y] at h1

theorem SymDomain.rename_eq_iff {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (D : SymDomain sizes A) (p : GroupPerm sizes) (x y : D.Dom) :
    D.rename p x = D.rename p y ↔ x = y :=
  ⟨D.rename_inj p, congrArg (D.rename p)⟩

abbrev SymDomain.unit {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] :
    SymDomain sizes A where
  Dom := Unit
  decEq := inferInstance
  all := [()]
  all_nodup := by simp
  all_complete := fun () => List.mem_cons_self ..
  rename _ _ := ()
  rename_identity _ := rfl
  rename_then _ _ _ := rfl
  rename_inverse _ _ := rfl
  rawOf _ := .atom (HasNatAtom.natAtom 0)
  rawOf_rename _ _ := rfl

def SymDomain.atoms {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (atomIds : List Nat) : SymDomain sizes A where
  Dom := Fin atomIds.length
  decEq := inferInstance
  all := List.finRange atomIds.length
  all_nodup := List.nodup_finRange atomIds.length
  all_complete := List.mem_finRange
  rename _ x := x
  rename_identity _ := rfl
  rename_then _ _ _ := rfl
  rename_inverse _ _ := rfl
  rawOf i := .atom (ops.atomVal atomIds[i])
  rawOf_rename _ _ := rfl

def SymDomain.group {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (g : Fin d) : SymDomain sizes A where
  Dom := Fin (sizes g)
  decEq := inferInstance
  all := List.finRange (sizes g)
  all_nodup := List.nodup_finRange (sizes g)
  all_complete := List.mem_finRange
  rename p i := (p g).toFun i
  rename_identity _ := rfl
  rename_then _ _ _ := rfl
  rename_inverse p i := (p g).left i
  rawOf i := .key ⟨g, i⟩
  rawOf_rename _ _ := rfl

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hinj h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    exact h.1 (hinj b a hfab ▸ hb)

def SymDomain.sum {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (D1 D2 : SymDomain sizes A) : SymDomain sizes A where
  Dom := D1.Dom ⊕ D2.Dom
  decEq := inferInstance
  all := D1.all.map Sum.inl ++ D2.all.map Sum.inr
  all_nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ h => Sum.inl.inj h) D1.all_nodup,
            nodup_map_inj (fun _ _ h => Sum.inr.inj h) D2.all_nodup, ?_⟩
    intro x hx y hy heq
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
    cases heq
  all_complete := by
    intro x
    cases x with
    | inl a => exact List.mem_append_left _ (List.mem_map_of_mem (D1.all_complete a))
    | inr b => exact List.mem_append_right _ (List.mem_map_of_mem (D2.all_complete b))
  rename p x := match x with
    | .inl a => .inl (D1.rename p a)
    | .inr b => .inr (D2.rename p b)
  rename_identity x := by cases x with | inl a => exact congrArg Sum.inl (D1.rename_identity a) | inr b => exact congrArg Sum.inr (D2.rename_identity b)
  rename_then p q x := by cases x with | inl a => exact congrArg Sum.inl (D1.rename_then p q a) | inr b => exact congrArg Sum.inr (D2.rename_then p q b)
  rename_inverse p x := by cases x with | inl a => exact congrArg Sum.inl (D1.rename_inverse p a) | inr b => exact congrArg Sum.inr (D2.rename_inverse p b)
  rawOf x := match x with
    | .inl a => D1.rawOf a
    | .inr b => D2.rawOf b
  rawOf_rename p x := by cases x with | inl a => exact D1.rawOf_rename p a | inr b => exact D2.rawOf_rename p b

abbrev SymDomain.prod {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (D1 D2 : SymDomain sizes A) : SymDomain sizes A where
  Dom := D1.Dom × D2.Dom
  decEq := inferInstance
  all := prodList D1.all D2.all
  all_nodup := prodList_nodup D1.all_nodup D2.all_nodup
  all_complete := fun ⟨a, b⟩ => mem_prodList (D1.all_complete a) (D2.all_complete b)
  rename p ab := (D1.rename p ab.1, D2.rename p ab.2)
  rename_identity := fun ⟨a, b⟩ => Prod.ext (D1.rename_identity a) (D2.rename_identity b)
  rename_then := fun p q ⟨a, b⟩ => Prod.ext (D1.rename_then p q a) (D2.rename_then p q b)
  rename_inverse := fun p ⟨a, b⟩ => Prod.ext (D1.rename_inverse p a) (D2.rename_inverse p b)
  rawOf ab := .seq [D1.rawOf ab.1, D2.rawOf ab.2]
  rawOf_rename p ab := by simp only [renameRaw, renameRawList, D1.rawOf_rename, D2.rawOf_rename]

/-- Nested finite tag-field domains `[D₀, ..., D_{r-1}]` whose count map encodes
as `[t₀ ∈ D₀ ↦ ... [t_{r-1} ∈ D_{r-1} ↦ Nat] ...]`. -/
inductive TagNest {d : Nat} (sizes : Fin d → Nat) (A : Type) [HasNatAtom A] where
  | nil : TagNest sizes A
  | cons (hd : SymDomain sizes A) (tl : TagNest sizes A) : TagNest sizes A

namespace TagNest
variable {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]

abbrev toSymDomain : TagNest sizes A → SymDomain sizes A
  | .nil => SymDomain.unit
  | .cons hd tl => SymDomain.prod hd tl.toSymDomain

abbrev Dom (tn : TagNest sizes A) : Type := tn.toSymDomain.Dom

def encodeRaw : (tn : TagNest sizes A) → (tn.Dom → Nat) → RawVal (Key sizes) A
  | .nil, f => .atom (HasNatAtom.natAtom (f ()))
  | .cons hd tl, f =>
      .fn (hd.all.map (fun x => (hd.rawOf x, tl.encodeRaw (fun y => f (x, y)))))

theorem encodeRaw_rename (p : GroupPerm sizes) :
    ∀ (tn : TagNest sizes A) (f : tn.Dom → Nat),
      ValEq (renameRaw p (tn.encodeRaw f))
        (tn.encodeRaw (fun t => f (tn.toSymDomain.rename p.inverse t)))
  | .nil, f => ValEq.refl _
  | .cons hd tl, f => by
    simp only [encodeRaw, renameRaw, renameRawPairs_eq_map, List.map_map]
    rw [ValEq.fn_iff]
    constructor
    · intro kv hkv
      rcases List.mem_map.mp hkv with ⟨x, _, rfl⟩
      refine ⟨(hd.rawOf (hd.rename p x),
               tl.encodeRaw (fun y => f (hd.rename p.inverse (hd.rename p x), tl.toSymDomain.rename p.inverse y))),
              List.mem_map_of_mem (hd.all_complete (hd.rename p x)), ?_, ?_⟩
      · simp only [Function.comp_apply, hd.rawOf_rename p x]
        exact ValEq.refl _
      · simp only [Function.comp_apply, hd.rename_inverse p x]
        exact encodeRaw_rename p tl (fun y => f (x, y))
    · intro q hq
      rcases List.mem_map.mp hq with ⟨y, _, rfl⟩
      let x := hd.rename p.inverse y
      refine ⟨(renameRaw p (hd.rawOf x), renameRaw p (tl.encodeRaw (fun z => f (x, z)))),
              List.mem_map_of_mem (hd.all_complete x), ?_, ?_⟩
      · simp only [hd.rawOf_rename p x, x, hd.rename_right p y]
        exact ValEq.refl _
      · exact encodeRaw_rename p tl (fun z => f (x, z))

/-- Extract the list of individual tag-field `Val`s from a tuple `t : tn.Dom`
(outermost tag field first). -/
def toVals : (tn : TagNest sizes A) → tn.Dom → List (Val sizes A)
  | .nil, () => []
  | .cons hd tl, (x, y) => mkVal (hd.rawOf x) :: tl.toVals y

theorem toVals_rename (p : GroupPerm sizes) :
    ∀ (tn : TagNest sizes A) (t : tn.Dom),
      tn.toVals (tn.toSymDomain.rename p t) = (tn.toVals t).map (renameVal p)
  | .nil, () => rfl
  | .cons hd tl, (x, y) => by
    simp only [toVals, List.map_cons, renameVal_mk, hd.rawOf_rename p x, toVals_rename p tl y]

end TagNest

/-- Optional outer index domain: `none` for scalar `R \in SUBSET Elem`,
`some D` for indexed `R \in [D -> SUBSET Elem]`. -/
abbrev idxDomain {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] :
    Option (SymDomain sizes A) → SymDomain sizes A
  | none => SymDomain.unit
  | some D => D

def encodeBufCountRaw {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (idxSpec : Option (SymDomain sizes A)) (tn : TagNest sizes A)
    (K : CountMap (idxDomain idxSpec).Dom tn.Dom) : RawVal (Key sizes) A :=
  match idxSpec with
  | none => tn.encodeRaw (K ())
  | some D => .fn (D.all.map (fun i => (D.rawOf i, tn.encodeRaw (K i))))

def encodeBufCount {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (idxSpec : Option (SymDomain sizes A)) (tn : TagNest sizes A)
    (K : CountMap (idxDomain idxSpec).Dom tn.Dom) : Val sizes A :=
  mkVal (encodeBufCountRaw idxSpec tn K)

def renameCountMap {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (idxDom tagDom : SymDomain sizes A) (p : GroupPerm sizes)
    (K : CountMap idxDom.Dom tagDom.Dom) : CountMap idxDom.Dom tagDom.Dom :=
  fun i t => K (idxDom.rename p.inverse i) (tagDom.rename p.inverse t)

theorem encodeBufCount_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (idxSpec : Option (SymDomain sizes A)) (tn : TagNest sizes A) (p : GroupPerm sizes)
    (K : CountMap (idxDomain idxSpec).Dom tn.Dom) :
    renameVal p (encodeBufCount idxSpec tn K) =
      encodeBufCount idxSpec tn (renameCountMap (idxDomain idxSpec) tn.toSymDomain p K) := by
  unfold encodeBufCount
  rw [renameVal_mk]
  apply Quotient.sound
  cases idxSpec with
  | none =>
    exact tn.encodeRaw_rename p (K ())
  | some D =>
    simp only [encodeBufCountRaw, renameRaw, renameRawPairs_eq_map, List.map_map]
    change ValEq _ _
    rw [ValEq.fn_iff]
    constructor
    · intro kv hkv
      rcases List.mem_map.mp hkv with ⟨i, _, rfl⟩
      refine ⟨(D.rawOf (D.rename p i),
               tn.encodeRaw (renameCountMap D tn.toSymDomain p K (D.rename p i))),
              List.mem_map_of_mem (D.all_complete (D.rename p i)), ?_, ?_⟩
      · simp only [Function.comp_apply, D.rawOf_rename p i]
        exact ValEq.refl _
      · simp only [Function.comp_apply]
        have hfun : renameCountMap D tn.toSymDomain p K (D.rename p i) =
            fun t => K i (tn.toSymDomain.rename p.inverse t) := by
          funext t; simp [renameCountMap, D.rename_inverse p i]
        rw [hfun]
        exact tn.encodeRaw_rename p (K i)
    · intro q hq
      rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
      let i := D.rename p.inverse j
      refine ⟨(renameRaw p (D.rawOf i), renameRaw p (tn.encodeRaw (K i))),
              List.mem_map_of_mem (D.all_complete i), ?_, ?_⟩
      · simp only [D.rawOf_rename p i, i, D.rename_right p j]
        exact ValEq.refl _
      · exact tn.encodeRaw_rename p (K i)

def pushList {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] :
    Env sizes A → List (Val sizes A) → Env sizes A
  | env, [] => env
  | env, v :: vs => pushList (push env v) vs

theorem renameEnv_pushList {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) :
    ∀ (env : Env sizes A) (vs : List (Val sizes A)),
      renameEnv p (pushList env vs) = pushList (renameEnv p env) (vs.map (renameVal p))
  | _, [] => rfl
  | env, v :: vs => by
    simp only [pushList, List.map_cons, ← renameEnv_push, renameEnv_pushList p (push env v) vs]

/-- Fairness action specification inside `MessageCountSymRule`:
- `wholeNext`: the fairness action is `Next` itself (`WF_vars(Next)` / `SF_vars(Next)`);
- `form f`: an equivariant `EquivRule.Form` over `(fullState c K, fullState c' K')`;
- `branches bs`: a finite disjunction of `Next` step branches `sb ∈ bs`. -/
inductive FairActionSpec (d VarCount StepCount : Nat) where
  | wholeNext
  | form (f : EquivRule.Form d (Fin VarCount))
  | branches (bs : List (Fin StepCount))

/-- Temporal action atom specification inside `MessageCountSymRule`:
- `form f`: a tag-only equivariant `EquivRule.Form` over `(fullState c K, fullState c' K')`;
- `angle act subMentionsBuf subForm`: a stepped action `<<act>>_sub` (such as `<<Next>>_vars`). -/
inductive ActionAtomSpec (d VarCount StepCount : Nat) where
  | form (f : EquivRule.Form d (Fin VarCount))
  | angle (act : FairActionSpec d VarCount StepCount) (subMentionsBuf : Bool) (subForm : EquivRule.Form d (Fin VarCount))

/-- Composed `MessageCount × EquivSym` model over one shared concrete source
transition system, certifying both safety (`OrbitQuotient`) and temporal
liveness (`TemporalSymRule.TemporalSystem`) with two-stage lasso lifting. -/
structure SymModel {d : Nat} (sizes : Fin d → Nat)
    (VarCount CoreCount InitCount StepCount StateAtomCount ActionAtomCount FairCount : Nat)
    (A : Type) [HasNatAtom A] where
  ops : AtomOps A
  idxSpec : Option (SymDomain sizes A)
  tagNest : TagNest sizes A
  identDom : SymDomain sizes A
  elemVal : tagNest.Dom × identDom.Dom → Val sizes A
  elemVal_rename : ∀ p e,
    renameVal p (elemVal e) = elemVal (tagNest.toSymDomain.rename p e.1, identDom.rename p e.2)
  varMap : Fin VarCount → Fin CoreCount ⊕ Unit
  poolExpr : EquivRule.Expr d (Fin CoreCount)
  initKind : Fin InitCount → InitBufKind
  stepKind : Fin StepCount → StepBufKind
  poolMonotone : Fin StepCount → Bool
  initPreserved : ∀ ib, initOk (initKind ib) = true
  stepPreserved : ∀ sb, stepOk (stepKind sb) (poolMonotone sb) = true
  initForm : Fin InitCount → Form d (Fin VarCount)
  stepForm : Fin StepCount → Form d (Fin VarCount)
  obsForm : Form d (Fin VarCount)
  initObsForm : Form d (Fin VarCount)
  constraintForm : Form d (Fin VarCount)
  actionConstraintForm : Form d (Fin VarCount)
  actionObsForm : Form d (Fin VarCount)
  dischargedSafe : Bool
  dischargedInitSafe : Bool
  dischargedConstraint : Bool
  stateAtoms : Fin StateAtomCount → StateAtomForm d (Fin VarCount)
  actionAtoms : Fin ActionAtomCount → ActionAtomSpec d VarCount StepCount
  fairStrong : Fin FairCount → Bool
  fairSubMentionsBuf : Fin FairCount → Bool
  fairEnabledIsGraph : Fin FairCount → Bool
  fairActionSpec : Fin FairCount → FairActionSpec d VarCount StepCount
  fairSubForm : Fin FairCount → Form d (Fin VarCount)
  fairRawEnabledForm : Fin FairCount → Form d (Fin VarCount)

def witnessEnvOf {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (idxSpec : Option (SymDomain sizes A)) (tn : TagNest sizes A)
    (w : (idxDomain idxSpec).Dom × tn.Dom) : Env sizes A :=
  let base := pushList emptyEnv (tn.toVals w.2)
  match idxSpec, w.1 with
  | none, _ => base
  | some D, i => push base (mkVal (D.rawOf i))

theorem witnessEnvOf_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (idxSpec : Option (SymDomain sizes A)) (tn : TagNest sizes A)
    (p : GroupPerm sizes) (w : (idxDomain idxSpec).Dom × tn.Dom) :
    renameEnv p (witnessEnvOf idxSpec tn w) =
      witnessEnvOf idxSpec tn ((idxDomain idxSpec).rename p w.1, tn.toSymDomain.rename p w.2) := by
  cases idxSpec with
  | none =>
    simp only [witnessEnvOf, renameEnv_pushList, renameEnv_empty, ← tn.toVals_rename p w.2]
  | some D =>
    simp only [witnessEnvOf, renameEnv_push, renameEnv_pushList, renameEnv_empty,
      ← tn.toVals_rename p w.2, renameVal_mk, D.rawOf_rename p w.1]

namespace SymModel
variable {d : Nat} {sizes : Fin d → Nat}
  {VarCount CoreCount InitCount StepCount StateAtomCount ActionAtomCount FairCount : Nat}
  {A : Type} [HasNatAtom A]
  (m : SymModel sizes VarCount CoreCount InitCount StepCount StateAtomCount ActionAtomCount FairCount A)

abbrev IdxDom := idxDomain m.idxSpec
abbrev TagDom := m.tagNest.toSymDomain
abbrev ElemDom := SymDomain.prod m.TagDom m.identDom
abbrev CoreState (_ : SymModel sizes VarCount CoreCount InitCount StepCount StateAtomCount ActionAtomCount FairCount A) :=
  EquivRule.State (Fin CoreCount) sizes A
abbrev FullState (_ : SymModel sizes VarCount CoreCount InitCount StepCount StateAtomCount ActionAtomCount FairCount A) :=
  EquivRule.State (Fin VarCount) sizes A
abbrev Witness := m.IdxDom.Dom × m.TagDom.Dom

def renameWitness (p : GroupPerm sizes) (w : m.Witness) : m.Witness :=
  (m.IdxDom.rename p w.1, m.TagDom.rename p w.2)

def witnessEnv (w : m.Witness) : Env sizes A :=
  witnessEnvOf m.idxSpec m.tagNest w

theorem witnessEnv_rename (p : GroupPerm sizes) (w : m.Witness) :
    renameEnv p (m.witnessEnv w) = m.witnessEnv (m.renameWitness p w) :=
  witnessEnvOf_rename m.idxSpec m.tagNest p w

def fullState (c : m.CoreState) (K : CountMap m.IdxDom.Dom m.TagDom.Dom) : m.FullState :=
  fun v => match m.varMap v with
    | .inl cv => c cv
    | .inr () => encodeBufCount m.idxSpec m.tagNest K

theorem fullState_rename (p : GroupPerm sizes) (c : m.CoreState) (K : CountMap m.IdxDom.Dom m.TagDom.Dom) :
    renameState p (m.fullState c K) =
      m.fullState (renameState p c) (renameCountMap m.IdxDom m.TagDom p K) := by
  funext v
  simp only [renameState, fullState]
  cases m.varMap v with
  | inl cv => rfl
  | inr u =>
    cases u
    exact encodeBufCount_rename m.idxSpec m.tagNest p K

def poolPred (c : m.CoreState) (e : m.ElemDom.Dom) : Bool :=
  @decide (Val.mem (m.elemVal e) (evalExpr m.ops c c emptyEnv m.poolExpr)) (Classical.propDecidable _)

theorem poolPred_rename (p : GroupPerm sizes) (c : m.CoreState) (e : m.ElemDom.Dom) :
    m.poolPred (renameState p c) (m.ElemDom.rename p e) = m.poolPred c e := by
  unfold poolPred
  have hmem :
      Val.mem (m.elemVal (m.ElemDom.rename p e)) (evalExpr m.ops (renameState p c) (renameState p c) emptyEnv m.poolExpr) ↔
      Val.mem (m.elemVal e) (evalExpr m.ops c c emptyEnv m.poolExpr) := by
    rw [← m.elemVal_rename p e]
    have he := evalExpr_equivariant p m.ops c c emptyEnv m.poolExpr
    rw [renameEnv_empty] at he
    rw [he]
    exact Val.mem_rename p _ _
  exact Bool.eq_iff_iff.mpr (by simp [hmem])

theorem poolBucketCount_rename (p : GroupPerm sizes) (c : m.CoreState) (t : m.TagDom.Dom) :
    bucketCount m.ElemDom.all Prod.fst (m.poolPred (renameState p c)) (m.TagDom.rename p t) =
      bucketCount m.ElemDom.all Prod.fst (m.poolPred c) t := by
  have hpool_eq : m.poolPred (renameState p c) = fun e => m.poolPred c (m.ElemDom.rename p.inverse e) := by
    funext e
    have h1 := m.poolPred_rename p c (m.ElemDom.rename p.inverse e)
    rwa [m.ElemDom.rename_right p e] at h1
  rw [hpool_eq]
  exact bucketCount_bijective_eq m.ElemDom.all m.ElemDom.all_nodup m.ElemDom.all_complete
    Prod.fst
    (m.ElemDom.rename p) (m.ElemDom.rename p.inverse)
    (fun e => m.ElemDom.rename_inverse p e)
    (fun e => m.ElemDom.rename_right p e)
    (m.TagDom.rename p) (m.TagDom.rename p.inverse)
    (fun k => m.TagDom.rename_inverse p k)
    (fun _ => rfl)
    (m.poolPred c) t

def evalStepBranchGuard (sb : Fin StepCount)
    (c : m.CoreState) (K : CountMap m.IdxDom.Dom m.TagDom.Dom)
    (c' : m.CoreState) (K' : CountMap m.IdxDom.Dom m.TagDom.Dom)
    (w : m.Witness) : Prop :=
  evalForm m.ops (m.fullState c K) (m.fullState c' K') (m.witnessEnv w) (m.stepForm sb)

theorem evalStepBranchGuard_rename (p : GroupPerm sizes) (sb : Fin StepCount)
    (c : m.CoreState) (K : CountMap m.IdxDom.Dom m.TagDom.Dom)
    (c' : m.CoreState) (K' : CountMap m.IdxDom.Dom m.TagDom.Dom) (w : m.Witness) :
    m.evalStepBranchGuard sb (renameState p c) (renameCountMap m.IdxDom m.TagDom p K)
      (renameState p c') (renameCountMap m.IdxDom m.TagDom p K') (m.renameWitness p w) ↔
    m.evalStepBranchGuard sb c K c' K' w := by
  unfold evalStepBranchGuard
  rw [← m.fullState_rename p c K, ← m.fullState_rename p c' K', ← m.witnessEnv_rename p w]
  exact evalForm_equivariant p m.ops (m.fullState c K) (m.fullState c' K') (m.witnessEnv w) (m.stepForm sb)

/-- Reduced step relation for a single step branch `sb` (used by `mcModel` and
by `.wholeNext` / `.branches` fairness specifications). -/
def stepBranchReducedRel (sb : Fin StepCount)
    (c : m.CoreState) (K : CountMap m.IdxDom.Dom m.TagDom.Dom)
    (c' : m.CoreState) (K' : CountMap m.IdxDom.Dom m.TagDom.Dom) : Prop :=
  ∃ w : m.Witness,
    (m.poolMonotone sb = true → ∀ e, m.poolPred c e = true → m.poolPred c' e = true) ∧
    stepBufReducedRel (m.stepKind sb) w.1 w.2
      (bucketCount m.ElemDom.all Prod.fst (m.poolPred c)) K K' ∧
    m.evalStepBranchGuard sb c K c' K' w

private theorem renameCountMap_apply (p : GroupPerm sizes) (K : CountMap m.IdxDom.Dom m.TagDom.Dom)
    (i : m.IdxDom.Dom) (t : m.TagDom.Dom) :
    renameCountMap m.IdxDom m.TagDom p K (m.IdxDom.rename p i) (m.TagDom.rename p t) = K i t := by
  simp [renameCountMap, m.IdxDom.rename_inverse, m.TagDom.rename_inverse]

private theorem renameCountMap_eq_iff (p : GroupPerm sizes) (K1 K2 : CountMap m.IdxDom.Dom m.TagDom.Dom) :
    renameCountMap m.IdxDom m.TagDom p K1 = renameCountMap m.IdxDom m.TagDom p K2 ↔ K1 = K2 := by
  constructor
  · intro h
    funext i t
    have h' := congrFun (congrFun h (m.IdxDom.rename p i)) (m.TagDom.rename p t)
    simpa only [m.renameCountMap_apply] using h'
  · intro h; subst h; rfl

theorem stepBranchReducedRel_rename (p : GroupPerm sizes) (sb : Fin StepCount)
    (c : m.CoreState) (K : CountMap m.IdxDom.Dom m.TagDom.Dom)
    (c' : m.CoreState) (K' : CountMap m.IdxDom.Dom m.TagDom.Dom) :
    m.stepBranchReducedRel sb (renameState p c) (renameCountMap m.IdxDom m.TagDom p K)
      (renameState p c') (renameCountMap m.IdxDom m.TagDom p K') ↔
    m.stepBranchReducedRel sb c K c' K' := by
  have hmono :
      (∀ e, m.poolPred (renameState p c) e = true → m.poolPred (renameState p c') e = true) ↔
      (∀ e, m.poolPred c e = true → m.poolPred c' e = true) := by
    constructor
    · intro h e he
      have h1 := h (m.ElemDom.rename p e) (by rw [m.poolPred_rename]; exact he)
      rwa [m.poolPred_rename] at h1
    · intro h e he
      let e0 := m.ElemDom.rename p.inverse e
      have he0 : m.ElemDom.rename p e0 = e := m.ElemDom.rename_right p e
      rw [← he0, m.poolPred_rename] at he ⊢
      exact h e0 he
  have hrel_w : ∀ w : m.Witness,
      stepBufReducedRel (m.stepKind sb) (m.IdxDom.rename p w.1) (m.TagDom.rename p w.2)
        (bucketCount m.ElemDom.all Prod.fst (m.poolPred (renameState p c)))
        (renameCountMap m.IdxDom m.TagDom p K) (renameCountMap m.IdxDom m.TagDom p K') ↔
      stepBufReducedRel (m.stepKind sb) w.1 w.2
        (bucketCount m.ElemDom.all Prod.fst (m.poolPred c)) K K' := by
    intro w
    unfold stepBufReducedRel
    have hupd :
        (fun i k => if i = m.IdxDom.rename p w.1 ∧ k = m.TagDom.rename p w.2
          then K w.1 w.2 + 1
          else renameCountMap m.IdxDom m.TagDom p K i k) =
        renameCountMap m.IdxDom m.TagDom p
          (fun i k => if i = w.1 ∧ k = w.2 then K w.1 w.2 + 1 else K i k) := by
      funext i k
      simp only [renameCountMap]
      have hi : (i = m.IdxDom.rename p w.1) ↔ (m.IdxDom.rename p.inverse i = w.1) := by
        constructor
        · intro h; subst h; exact m.IdxDom.rename_inverse p w.1
        · intro h; rw [← h, m.IdxDom.rename_right p i]
      have hk : (k = m.TagDom.rename p w.2) ↔ (m.TagDom.rename p.inverse k = w.2) := by
        constructor
        · intro h; subst h; exact m.TagDom.rename_inverse p w.2
        · intro h; rw [← h, m.TagDom.rename_right p k]
      simp only [hi, hk]
    have hresIdx :
        (fun i => if i = m.IdxDom.rename p w.1 then fun _ => 0 else renameCountMap m.IdxDom m.TagDom p K i) =
        renameCountMap m.IdxDom m.TagDom p (fun i => if i = w.1 then fun _ => 0 else K i) := by
      funext i k
      have hi : (i = m.IdxDom.rename p w.1) ↔ (m.IdxDom.rename p.inverse i = w.1) := by
        constructor
        · intro h; subst h; exact m.IdxDom.rename_inverse p w.1
        · intro h; rw [← h, m.IdxDom.rename_right p i]
      by_cases h1 : i = m.IdxDom.rename p w.1
      · simp only [renameCountMap, h1, ↓reduceIte, m.IdxDom.rename_inverse p w.1]
      · have h2 : m.IdxDom.rename p.inverse i ≠ w.1 := fun heq => h1 (hi.mpr heq)
        simp only [renameCountMap, h1, h2, ↓reduceIte]
    cases m.stepKind sb with
    | frame => exact m.renameCountMap_eq_iff p K' K
    | insertFresh =>
      dsimp only
      rw [m.renameCountMap_apply, m.poolBucketCount_rename, hupd, m.renameCountMap_eq_iff]
    | insertAny =>
      dsimp only
      rw [m.renameCountMap_apply, m.poolBucketCount_rename, hupd, m.renameCountMap_eq_iff, m.renameCountMap_eq_iff]
    | insertSubset fromDiff nonEmpty =>
      have hinc :
          (∃ k, renameCountMap m.IdxDom m.TagDom p K (m.IdxDom.rename p w.1) k <
                  renameCountMap m.IdxDom m.TagDom p K' (m.IdxDom.rename p w.1) k) ↔
          (∃ k, K w.1 k < K' w.1 k) := by
        constructor
        · rintro ⟨k, hk⟩
          let k0 := m.TagDom.rename p.inverse k
          have hk0 : m.TagDom.rename p k0 = k := m.TagDom.rename_right p k
          rw [← hk0, m.renameCountMap_apply, m.renameCountMap_apply] at hk
          exact ⟨k0, hk⟩
        · rintro ⟨k, hk⟩
          exact ⟨m.TagDom.rename p k, by rwa [m.renameCountMap_apply, m.renameCountMap_apply]⟩
      have hpos :
          (∃ k, 0 < renameCountMap m.IdxDom m.TagDom p K (m.IdxDom.rename p w.1) k) ↔
          (∃ k, 0 < K w.1 k) := by
        constructor
        · rintro ⟨k, hk⟩
          let k0 := m.TagDom.rename p.inverse k
          have hk0 : m.TagDom.rename p k0 = k := m.TagDom.rename_right p k
          rw [← hk0, m.renameCountMap_apply] at hk
          exact ⟨k0, hk⟩
        · rintro ⟨k, hk⟩
          exact ⟨m.TagDom.rename p k, by rwa [m.renameCountMap_apply]⟩
      apply and_congr
      · constructor
        · intro h k
          have hk := h (m.TagDom.rename p k)
          rwa [m.renameCountMap_apply, m.renameCountMap_apply, m.poolBucketCount_rename] at hk
        · intro h k
          let k0 := m.TagDom.rename p.inverse k
          have hk0 : m.TagDom.rename p k0 = k := m.TagDom.rename_right p k
          rw [← hk0, m.renameCountMap_apply, m.renameCountMap_apply, m.poolBucketCount_rename]
          exact h k0
      · apply and_congr
        · constructor
          · intro h i hi
            have hne : m.IdxDom.rename p i ≠ m.IdxDom.rename p w.1 := fun heq => hi (m.IdxDom.rename_inj p heq)
            have hi' := h (m.IdxDom.rename p i) hne
            funext k
            have hk := congrFun hi' (m.TagDom.rename p k)
            simpa only [m.renameCountMap_apply] using hk
          · intro h i hi
            let i0 := m.IdxDom.rename p.inverse i
            have hi0 : m.IdxDom.rename p i0 = i := m.IdxDom.rename_right p i
            have hne : i0 ≠ w.1 := fun heq => hi (by rw [← hi0, heq])
            funext k
            let k0 := m.TagDom.rename p.inverse k
            have hk0 : m.TagDom.rename p k0 = k := m.TagDom.rename_right p k
            rw [← hi0, ← hk0, m.renameCountMap_apply, m.renameCountMap_apply]
            exact congrFun (h i0 hne) k0
        · apply imp_congr_right
          intro _
          cases fromDiff
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact or_congr hinc hpos
          · simp only [↓reduceIte]; exact hinc
    | resetIdx => dsimp only; rw [hresIdx, m.renameCountMap_eq_iff]
    | resetAll =>
      change (renameCountMap m.IdxDom m.TagDom p K' = renameCountMap m.IdxDom m.TagDom p (fun _ _ => 0)) ↔ _
      exact m.renameCountMap_eq_iff p K' (fun _ _ => 0)
    | bad => exact Iff.rfl
  unfold stepBranchReducedRel
  constructor
  · rintro ⟨w', hm, hrel, hguard⟩
    let w : m.Witness := (m.IdxDom.rename p.inverse w'.1, m.TagDom.rename p.inverse w'.2)
    have hw : m.renameWitness p w = w' := Prod.ext (m.IdxDom.rename_right p w'.1) (m.TagDom.rename_right p w'.2)
    rw [← hw] at hguard hrel
    exact ⟨w, fun hpm => hmono.mp (hm hpm), (hrel_w w).mp hrel,
      (m.evalStepBranchGuard_rename p sb c K c' K' w).mp hguard⟩
  · rintro ⟨w, hm, hrel, hguard⟩
    exact ⟨m.renameWitness p w, fun hpm => hmono.mpr (hm hpm), (hrel_w w).mpr hrel,
      (m.evalStepBranchGuard_rename p sb c K c' K' w).mpr hguard⟩

def evalFairActionSpec (spec : FairActionSpec d VarCount StepCount)
    (c : m.CoreState) (K : CountMap m.IdxDom.Dom m.TagDom.Dom)
    (c' : m.CoreState) (K' : CountMap m.IdxDom.Dom m.TagDom.Dom) : Prop :=
  match spec with
  | .wholeNext => ∃ sb : Fin StepCount, m.stepBranchReducedRel sb c K c' K'
  | .form f => evalForm m.ops (m.fullState c K) (m.fullState c' K') emptyEnv f
  | .branches bs => ∃ sb ∈ bs, m.stepBranchReducedRel sb c K c' K'

theorem evalFairActionSpec_rename (p : GroupPerm sizes) (spec : FairActionSpec d VarCount StepCount)
    (c : m.CoreState) (K : CountMap m.IdxDom.Dom m.TagDom.Dom)
    (c' : m.CoreState) (K' : CountMap m.IdxDom.Dom m.TagDom.Dom) :
    m.evalFairActionSpec spec (renameState p c) (renameCountMap m.IdxDom m.TagDom p K)
      (renameState p c') (renameCountMap m.IdxDom m.TagDom p K') ↔
    m.evalFairActionSpec spec c K c' K' := by
  unfold evalFairActionSpec
  cases spec with
  | wholeNext =>
    exact exists_congr (fun sb => m.stepBranchReducedRel_rename p sb c K c' K')
  | form f =>
    rw [← m.fullState_rename p c K, ← m.fullState_rename p c' K']
    have h := evalForm_equivariant p m.ops (m.fullState c K) (m.fullState c' K') emptyEnv f
    rwa [renameEnv_empty] at h
  | branches bs =>
    exact exists_congr (fun sb => and_congr_right (fun _ => m.stepBranchReducedRel_rename p sb c K c' K'))

def evalFairAction (k : Fin FairCount)
    (c : m.CoreState) (K : CountMap m.IdxDom.Dom m.TagDom.Dom)
    (c' : m.CoreState) (K' : CountMap m.IdxDom.Dom m.TagDom.Dom) : Prop :=
  m.evalFairActionSpec (m.fairActionSpec k) c K c' K'

theorem evalFairAction_rename (p : GroupPerm sizes) (k : Fin FairCount)
    (c : m.CoreState) (K : CountMap m.IdxDom.Dom m.TagDom.Dom)
    (c' : m.CoreState) (K' : CountMap m.IdxDom.Dom m.TagDom.Dom) :
    m.evalFairAction k (renameState p c) (renameCountMap m.IdxDom m.TagDom p K)
      (renameState p c') (renameCountMap m.IdxDom m.TagDom p K') ↔
    m.evalFairAction k c K c' K' :=
  m.evalFairActionSpec_rename p (m.fairActionSpec k) c K c' K'

def evalActionAtom (j : Fin ActionAtomCount)
    (c : m.CoreState) (K : CountMap m.IdxDom.Dom m.TagDom.Dom)
    (c' : m.CoreState) (K' : CountMap m.IdxDom.Dom m.TagDom.Dom) : Prop :=
  match m.actionAtoms j with
  | .form f => evalForm m.ops (m.fullState c K) (m.fullState c' K') emptyEnv f
  | .angle act subBuf subForm =>
      m.evalFairActionSpec act c K c' K' ∧
      (evalForm m.ops (m.fullState c K) (m.fullState c' K') emptyEnv subForm ∨
        (subBuf = true ∧ K' ≠ K))

theorem evalActionAtom_rename (p : GroupPerm sizes) (j : Fin ActionAtomCount)
    (c : m.CoreState) (K : CountMap m.IdxDom.Dom m.TagDom.Dom)
    (c' : m.CoreState) (K' : CountMap m.IdxDom.Dom m.TagDom.Dom) :
    m.evalActionAtom j (renameState p c) (renameCountMap m.IdxDom m.TagDom p K)
      (renameState p c') (renameCountMap m.IdxDom m.TagDom p K') ↔
    m.evalActionAtom j c K c' K' := by
  unfold evalActionAtom
  cases m.actionAtoms j with
  | form f =>
    rw [← m.fullState_rename p c K, ← m.fullState_rename p c' K']
    have h := evalForm_equivariant p m.ops (m.fullState c K) (m.fullState c' K') emptyEnv f
    rwa [renameEnv_empty] at h
  | angle act subBuf subForm =>
    apply and_congr
    · exact m.evalFairActionSpec_rename p act c K c' K'
    · apply or_congr
      · rw [← m.fullState_rename p c K, ← m.fullState_rename p c' K']
        have h := evalForm_equivariant p m.ops (m.fullState c K) (m.fullState c' K') emptyEnv subForm
        rwa [renameEnv_empty] at h
      · apply and_congr_right
        intro _
        exact not_congr (m.renameCountMap_eq_iff p K' K)

def evalStateAtom (i : Fin StateAtomCount)
    (c : m.CoreState) (K : CountMap m.IdxDom.Dom m.TagDom.Dom) : Prop :=
  match m.stateAtoms i with
  | .pred f => evalForm m.ops (m.fullState c K) (m.fullState c K) emptyEnv f
  | .enabled a => ∃ (c' : m.CoreState) (K' : CountMap m.IdxDom.Dom m.TagDom.Dom),
      evalForm m.ops (m.fullState c K) (m.fullState c' K') emptyEnv a

theorem evalStateAtom_rename (p : GroupPerm sizes) (i : Fin StateAtomCount)
    (c : m.CoreState) (K : CountMap m.IdxDom.Dom m.TagDom.Dom) :
    m.evalStateAtom i (renameState p c) (renameCountMap m.IdxDom m.TagDom p K) ↔
      m.evalStateAtom i c K := by
  unfold evalStateAtom
  cases m.stateAtoms i with
  | pred f =>
    rw [← m.fullState_rename p c K]
    have h := evalForm_equivariant p m.ops (m.fullState c K) (m.fullState c K) emptyEnv f
    rwa [renameEnv_empty] at h
  | enabled a =>
    constructor
    · rintro ⟨c', K', ha⟩
      let c0 := renameState p.inverse c'
      let K0 := renameCountMap m.IdxDom m.TagDom p.inverse K'
      have hc0 : renameState p c0 = c' := by
        funext v; simp [c0, renameState, renameVal_right]
      have hK0 : renameCountMap m.IdxDom m.TagDom p K0 = K' := by
        funext idx t; simp [K0, renameCountMap, m.IdxDom.rename_inverse, m.TagDom.rename_inverse]
      rw [← hc0, ← hK0, ← m.fullState_rename p c K, ← m.fullState_rename p c0 K0] at ha
      have h := evalForm_equivariant p m.ops (m.fullState c K) (m.fullState c0 K0) emptyEnv a
      rw [renameEnv_empty] at h
      exact ⟨c0, K0, h.mp ha⟩
    · rintro ⟨c', K', ha⟩
      refine ⟨renameState p c', renameCountMap m.IdxDom m.TagDom p K', ?_⟩
      rw [← m.fullState_rename p c K, ← m.fullState_rename p c' K']
      have h := evalForm_equivariant p m.ops (m.fullState c K) (m.fullState c' K') emptyEnv a
      rw [renameEnv_empty] at h
      exact h.mpr ha

/-- Stage 1: Konnov–Widder `MessageCountRule.Model` over the shared concrete model. -/
def mcModel : MessageCountRule.Model m.CoreState m.IdxDom.Dom m.TagDom.Dom m.ElemDom.Dom m.Witness
    InitCount StepCount StateAtomCount ActionAtomCount FairCount where
  allElems := m.ElemDom.all
  allElems_nodup := m.ElemDom.all_nodup
  allElems_complete := m.ElemDom.all_complete
  tag := Prod.fst
  pool := m.poolPred
  initKind := m.initKind
  stepKind := m.stepKind
  poolMonotone := m.poolMonotone
  initPreserved := m.initPreserved
  stepPreserved := m.stepPreserved
  initGuard ib c K _ := evalForm m.ops (m.fullState c K) (m.fullState c K) emptyEnv (m.initForm ib)
  stepGuard := m.evalStepBranchGuard
  stepIdx _ w := w.1
  stepTag _ w := w.2
  observe c K := evalForm m.ops (m.fullState c K) (m.fullState c K) emptyEnv m.obsForm
  dischargedSafe c R := if m.dischargedSafe then ∀ i, subset (R i) (m.poolPred c) else True
  dischargedSafe_of_valid c R hv := by
    cases m.dischargedSafe
    · exact trivial
    · exact hv
  initObserve c K := evalForm m.ops (m.fullState c K) (m.fullState c K) emptyEnv m.initObsForm
  dischargedInitSafe c R := if m.dischargedInitSafe then ∀ i, subset (R i) (m.poolPred c) else True
  dischargedInitSafe_of_valid c R hv := by
    cases m.dischargedInitSafe
    · exact trivial
    · exact hv
  constraint c K := evalForm m.ops (m.fullState c K) (m.fullState c K) emptyEnv m.constraintForm
  dischargedConstraint c R := if m.dischargedConstraint then ∀ i, subset (R i) (m.poolPred c) else True
  dischargedConstraint_of_valid c R hv := by
    cases m.dischargedConstraint
    · exact trivial
    · exact hv
  actionConstraint c K c' K' := evalForm m.ops (m.fullState c K) (m.fullState c' K') emptyEnv m.actionConstraintForm
  actionObserve c K c' K' := evalForm m.ops (m.fullState c K) (m.fullState c' K') emptyEnv m.actionObsForm
  stateAtom := m.evalStateAtom
  actionAtom := m.evalActionAtom
  fairStrong := m.fairStrong
  fairAction := m.evalFairAction
  fairSub k c K c' K' := evalForm m.ops (m.fullState c K) (m.fullState c' K') emptyEnv (m.fairSubForm k)
  fairSubMentionsBuf := m.fairSubMentionsBuf
  fairEnabledIsGraph := m.fairEnabledIsGraph
  fairRawEnabled k c K := evalForm m.ops (m.fullState c K) (m.fullState c K) emptyEnv (m.fairRawEnabledForm k)

abbrev RState := m.mcModel.ReducedState

def renameReduced (p : GroupPerm sizes) (r : m.RState) : m.RState :=
  (renameState p r.1, renameCountMap m.IdxDom m.TagDom p r.2)

theorem renameReduced_identity (r : m.RState) :
    m.renameReduced GroupPerm.identity r = r := by
  rcases r with ⟨c, K⟩
  dsimp only [renameReduced]
  apply Prod.ext
  · exact renameState_identity c
  · funext i t
    have hid : GroupPerm.identity.inverse = (GroupPerm.identity : GroupPerm sizes) := by funext g; rfl
    simp only [renameCountMap, hid, m.IdxDom.rename_identity, m.TagDom.rename_identity]

theorem renameReduced_then (p q : GroupPerm sizes) (r : m.RState) :
    m.renameReduced (p.then q) r = m.renameReduced q (m.renameReduced p r) := by
  rcases r with ⟨c, K⟩
  dsimp only [renameReduced]
  apply Prod.ext
  · exact renameState_then p q c
  · funext i t
    have hinv : (p.then q).inverse = q.inverse.then p.inverse := by funext g; rfl
    simp only [renameCountMap, hinv, m.IdxDom.rename_then, m.TagDom.rename_then]

theorem renameReduced_inverse (p : GroupPerm sizes) (r : m.RState) :
    m.renameReduced p.inverse (m.renameReduced p r) = r := by
  rcases r with ⟨c, K⟩
  dsimp only [renameReduced]
  apply Prod.ext
  · exact renameState_inverse p c
  · funext i t
    have hinv : p.inverse.inverse = p := by funext g; rfl
    simp only [renameCountMap, hinv, m.IdxDom.rename_inverse, m.TagDom.rename_inverse]

theorem reduced_initial_rename (p : GroupPerm sizes) (r : m.RState) :
    m.mcModel.reduced.initial (m.renameReduced p r) ↔ m.mcModel.reduced.initial r := by
  rcases r with ⟨c, K⟩
  simp only [MessageCountRule.Model.reduced, MessageCountRule.Model.initReducedRel, renameReduced]
  apply exists_congr
  intro ib
  apply exists_congr
  intro _
  apply and_congr
  · change (match m.initKind ib with
            | .empty => renameCountMap m.IdxDom m.TagDom p K = fun _ _ => 0
            | .eqPool => renameCountMap m.IdxDom m.TagDom p K =
                fun _ k => bucketCount m.ElemDom.all Prod.fst (m.poolPred (renameState p c)) k
            | .subsetPool => ∀ i k, renameCountMap m.IdxDom m.TagDom p K i k ≤
                bucketCount m.ElemDom.all Prod.fst (m.poolPred (renameState p c)) k
            | .bad => False) ↔
           (match m.initKind ib with
            | .empty => K = fun _ _ => 0
            | .eqPool => K = fun _ k => bucketCount m.ElemDom.all Prod.fst (m.poolPred c) k
            | .subsetPool => ∀ i k, K i k ≤ bucketCount m.ElemDom.all Prod.fst (m.poolPred c) k
            | .bad => False)
    cases m.initKind ib with
    | empty => exact m.renameCountMap_eq_iff p K (fun _ _ => 0)
    | eqPool =>
      have hpc : (fun (_ : m.IdxDom.Dom) (k : m.TagDom.Dom) =>
            bucketCount m.ElemDom.all Prod.fst (m.poolPred (renameState p c)) k) =
          renameCountMap m.IdxDom m.TagDom p
            (fun _ k => bucketCount m.ElemDom.all Prod.fst (m.poolPred c) k) := by
        funext _ k
        simp only [renameCountMap]
        have hk := m.poolBucketCount_rename p c (m.TagDom.rename p.inverse k)
        rwa [m.TagDom.rename_right p k] at hk
      rw [hpc, m.renameCountMap_eq_iff]
    | subsetPool =>
      constructor
      · intro h i k
        have h' := h (m.IdxDom.rename p i) (m.TagDom.rename p k)
        rwa [m.renameCountMap_apply, m.poolBucketCount_rename] at h'
      · intro h i k
        let i0 := m.IdxDom.rename p.inverse i
        let k0 := m.TagDom.rename p.inverse k
        have hi0 : m.IdxDom.rename p i0 = i := m.IdxDom.rename_right p i
        have hk0 : m.TagDom.rename p k0 = k := m.TagDom.rename_right p k
        rw [← hi0, ← hk0, m.renameCountMap_apply, m.poolBucketCount_rename]
        exact h i0 k0
    | bad => exact Iff.rfl
  · change evalForm m.ops (m.fullState (renameState p c) (renameCountMap m.IdxDom m.TagDom p K))
        (m.fullState (renameState p c) (renameCountMap m.IdxDom m.TagDom p K)) emptyEnv (m.initForm ib) ↔
      evalForm m.ops (m.fullState c K) (m.fullState c K) emptyEnv (m.initForm ib)
    rw [← m.fullState_rename p c K]
    have h := evalForm_equivariant p m.ops (m.fullState c K) (m.fullState c K) emptyEnv (m.initForm ib)
    rwa [renameEnv_empty] at h

theorem reduced_next_iff (r r' : m.RState) :
    m.mcModel.reduced.next r r' ↔ ∃ sb : Fin StepCount, m.stepBranchReducedRel sb r.1 r.2 r'.1 r'.2 := by
  unfold MessageCountRule.Model.reduced stepBranchReducedRel MessageCountRule.Model.stepReducedRel
  apply exists_congr
  intro sb
  apply exists_congr
  intro w
  apply and_congr
  · unfold MessageCountRule.Model.poolRel subset
    cases h : m.poolMonotone sb
    · simp only [mcModel, h, Bool.false_eq_true, ↓reduceIte, false_implies]
    · simp only [mcModel, h, ↓reduceIte, true_implies]
  · exact Iff.rfl

theorem reduced_next_rename (p : GroupPerm sizes) (r r' : m.RState) :
    m.mcModel.reduced.next (m.renameReduced p r) (m.renameReduced p r') ↔
      m.mcModel.reduced.next r r' := by
  rw [m.reduced_next_iff, m.reduced_next_iff]
  exact exists_congr (fun sb => m.stepBranchReducedRel_rename p sb r.1 r.2 r'.1 r'.2)

private theorem form_rename_state (p : GroupPerm sizes) (f : Form d (Fin VarCount)) (r : m.RState) :
    evalForm m.ops (m.fullState (m.renameReduced p r).1 (m.renameReduced p r).2)
      (m.fullState (m.renameReduced p r).1 (m.renameReduced p r).2) emptyEnv f ↔
    evalForm m.ops (m.fullState r.1 r.2) (m.fullState r.1 r.2) emptyEnv f := by
  simp only [renameReduced]
  rw [← m.fullState_rename p r.1 r.2]
  have h := evalForm_equivariant p m.ops (m.fullState r.1 r.2) (m.fullState r.1 r.2) emptyEnv f
  rwa [renameEnv_empty] at h

private theorem form_rename_step (p : GroupPerm sizes) (f : Form d (Fin VarCount)) (r r' : m.RState) :
    evalForm m.ops (m.fullState (m.renameReduced p r).1 (m.renameReduced p r).2)
      (m.fullState (m.renameReduced p r').1 (m.renameReduced p r').2) emptyEnv f ↔
    evalForm m.ops (m.fullState r.1 r.2) (m.fullState r'.1 r'.2) emptyEnv f := by
  simp only [renameReduced]
  rw [← m.fullState_rename p r.1 r.2, ← m.fullState_rename p r'.1 r'.2]
  have h := evalForm_equivariant p m.ops (m.fullState r.1 r.2) (m.fullState r'.1 r'.2) emptyEnv f
  rwa [renameEnv_empty] at h

/-- Stage 2: Full-product `OrbitQuotient` on the message-count-reduced system. -/
def oq : OrbitQuotient sizes m.RState where
  system := m.mcModel.constrainedReduced
  rename := m.renameReduced
  rename_identity := m.renameReduced_identity
  rename_then := m.renameReduced_then
  rename_inverse := m.renameReduced_inverse
  next_rename p _ r r' h := (m.reduced_next_rename p r r').mpr h
  safe_rename p _ r := m.form_rename_state p m.obsForm r
  initSafe_rename p _ r := m.form_rename_state p m.initObsForm r
  constraint_rename p _ r := m.form_rename_state p m.constraintForm r
  actionConstraint_rename p _ r r' := m.form_rename_step p m.actionConstraintForm r r'
  actionSafe_rename p _ r r' := m.form_rename_step p m.actionObsForm r r'

theorem reachable_reduced_rename (p : GroupPerm sizes) {r : m.RState}
    (hr : Reachable m.mcModel.reduced r) :
    Reachable m.mcModel.reduced (m.renameReduced p r) := by
  induction hr with
  | initial h0 => exact Reachable.initial ((m.reduced_initial_rename p _).mpr h0)
  | step _ hstep ih => exact Reachable.step ih ((m.reduced_next_rename p _ _).mpr hstep)

def renameReachable (p : GroupPerm sizes) (r : Subtype (Reachable m.mcModel.reduced)) :
    Subtype (Reachable m.mcModel.reduced) :=
  ⟨m.renameReduced p r.val, m.reachable_reduced_rename p r.property⟩

/-- Stage 2 restricted to reachable reduced states so it composes directly with
`m.mcModel.certificate` and `m.mcModel.constrained_certificate` via
`TlxOptimization.compose` / `TlxOptimization.composeConstrained`. -/
def oqReachable : OrbitQuotient sizes (Subtype (Reachable m.mcModel.reduced)) where
  system := reachableConstrainedSystem m.mcModel.constrainedReduced
  rename := m.renameReachable
  rename_identity r := Subtype.ext (m.renameReduced_identity r.val)
  rename_then p q r := Subtype.ext (m.renameReduced_then p q r.val)
  rename_inverse p r := Subtype.ext (m.renameReduced_inverse p r.val)
  next_rename p _ r r' h := (m.reduced_next_rename p r.val r'.val).mpr h
  safe_rename p _ r := m.form_rename_state p m.obsForm r.val
  initSafe_rename p _ r := m.form_rename_state p m.initObsForm r.val
  constraint_rename p _ r := m.form_rename_state p m.constraintForm r.val
  actionConstraint_rename p _ r r' := m.form_rename_step p m.actionConstraintForm r.val r'.val
  actionSafe_rename p _ r r' := m.form_rename_step p m.actionObsForm r.val r'.val

/-! ### Composed Safety & Constrained-Safety Certificates -/

def concrete : System m.mcModel.ConcreteState := m.mcModel.concrete
def reachableBefore : System (Subtype (Reachable m.mcModel.concrete)) := reachableSystem m.mcModel.concrete
def intermediate : System (Subtype (Reachable m.mcModel.reduced)) := reachableSystem m.mcModel.reduced
def reduced : System (QState m.oqReachable) := m.oqReachable.reduced
def rawReduced : System (QState m.oq) := m.oq.reduced
def stage1Project := m.mcModel.application.project
def project : Subtype (Reachable m.mcModel.concrete) → QState m.oqReachable :=
  fun s => m.oqReachable.symProject (m.stage1Project s)
def rawProject (s : m.mcModel.ConcreteState) : QState m.oq :=
  m.oq.symProject (m.mcModel.project s)

theorem msg_count_certificate :
    Certificate m.reachableBefore m.intermediate m.stage1Project :=
  m.mcModel.certificate

theorem sym_certificate :
    Certificate m.intermediate m.reduced m.oqReachable.symProject :=
  m.oqReachable.symmetry_certificate

theorem certificate :
    Certificate m.reachableBefore m.reduced m.project := by
  change Certificate m.reachableBefore m.reduced (fun s => m.oqReachable.symProject (m.stage1Project s))
  exact TlxOptimization.compose m.msg_count_certificate m.sym_certificate

theorem optimization_correct :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ q, Reachable m.rawReduced q → m.rawReduced.safe q) :=
  m.mcModel.optimization_correct.trans m.oq.optimization_correct

theorem specification_correct :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ q, Reachable (withStuttering m.rawReduced) q → m.rawReduced.safe q) :=
  m.mcModel.specification_correct.trans m.oq.specification_correct

theorem counterexample_lifts {q} (hq : Reachable m.rawReduced q) (bad : ¬ m.rawReduced.safe q) :
    ∃ s, Reachable m.concrete s ∧ m.rawProject s = q ∧ ¬ m.concrete.safe s := by
  obtain ⟨r, hr, hpr, hbad_r⟩ := m.oq.counterexample_lifts hq bad
  obtain ⟨s, hs, hps, hbad_s⟩ := m.mcModel.counterexample_lifts hr hbad_r
  exact ⟨s, hs, by simp only [rawProject, hps, hpr], hbad_s⟩

theorem deadlock_preserved {s : m.mcModel.ConcreteState} (hs : Reachable m.concrete s) :
    (¬ ∃ t, m.concrete.next s t) ↔ (¬ ∃ q, m.rawReduced.next (m.rawProject s) q) :=
  (m.mcModel.deadlock_preserved hs).trans (m.oq.deadlock_preserved (m.mcModel.project s))

theorem orbit_key_equivalent (r1 r2 : m.RState) :
    m.oq.symProject r1 = m.oq.symProject r2 ↔ m.oq.Orbit r1 r2 :=
  m.oq.orbit_key_equivalent r1 r2

theorem constrained_certificate :
    ConstrainedCertificate
      (reachableConstrainedSystem m.mcModel.constrainedConcrete)
      m.oqReachable.constrainedReduced
      m.project := by
  change ConstrainedCertificate (reachableConstrainedSystem m.mcModel.constrainedConcrete)
    m.oqReachable.constrainedReduced (fun s => m.oqReachable.symProject (m.stage1Project s))
  exact TlxOptimization.composeConstrained m.mcModel.constrained_certificate
    m.oqReachable.symmetry_constrained_certificate

theorem constrained_optimization_correct :
    ConstrainedSafe m.mcModel.constrainedConcrete ↔
    ConstrainedSafe m.oq.constrainedReduced :=
  m.mcModel.constrained_optimization_correct.trans
    (constrained_safety_iff m.oq.symmetry_constrained_certificate)

/-! ### Composed Temporal Liveness & Two-Stage Periodic Lasso Lifting -/

/-- Stage 2 temporal system on `m.oq` matching `m.mcModel`'s reduced temporal
semantics definitionally on every atom and fairness obligation. -/
def temporalSystem : TemporalSystem sizes m.RState where
  oq := m.oq
  numStateAtoms := StateAtomCount
  numActionAtoms := ActionAtomCount
  numFair := FairCount
  stateAtom i r := m.mcModel.stateAtom i r.1 r.2
  actionAtom j r r' := m.mcModel.actionAtom j r.1 r.2 r'.1 r'.2
  fairTaken k r r' := m.mcModel.reducedFairTaken k r r'
  fairStrong := m.fairStrong
  fairEnabledSpec k :=
    if m.fairEnabledIsGraph k then .graphStep
    else .statePred (fun r => m.mcModel.fairRawEnabled k r.1 r.2)
  stateAtom_rename p _ i r := m.evalStateAtom_rename p i r.1 r.2
  actionAtom_rename p _ j r r' := m.evalActionAtom_rename p j r.1 r.2 r'.1 r'.2
  fairTaken_rename p _ k r r' := by
    unfold MessageCountRule.Model.reducedFairTaken
    apply and_congr
    · exact m.evalFairAction_rename p k r.1 r.2 r'.1 r'.2
    · apply or_congr
      · exact m.form_rename_step p (m.fairSubForm k) r r'
      · apply and_congr_right
        intro _
        exact not_congr (m.renameCountMap_eq_iff p r'.2 r.2)
  fairEnabledSpec_rename p _ k := by
    cases h : m.fairEnabledIsGraph k
    · simp only [Bool.false_eq_true]
      intro r
      exact m.form_rename_state p (m.fairRawEnabledForm k) r
    · trivial

private theorem ts_fairEnabled_iff (k : Fin FairCount) (r : m.RState) :
    m.temporalSystem.fairEnabled k r ↔ m.mcModel.reducedFairEnabled k r := by
  unfold TemporalSystem.fairEnabled MessageCountRule.Model.reducedFairEnabled
  by_cases h : m.fairEnabledIsGraph k = true
  · have h1 : m.temporalSystem.fairEnabledSpec k = .graphStep := by
      change (if m.fairEnabledIsGraph k = true then _ else _) = _
      simp [h]
    have h2 : m.mcModel.fairEnabledIsGraph k = true := h
    rw [h1, h2]
    simp only [↓reduceIte]
    apply exists_congr
    intro r'
    apply and_congr_left
    intro _
    exact or_congr Iff.rfl eq_comm
  · have h1 : m.temporalSystem.fairEnabledSpec k = .statePred (fun r => m.mcModel.fairRawEnabled k r.1 r.2) := by
      change (if m.fairEnabledIsGraph k = true then _ else _) = _
      simp [h]
    have h2 : m.mcModel.fairEnabledIsGraph k = false := Bool.eq_false_iff.mpr h
    rw [h1, h2]
    simp only [Bool.false_eq_true, ↓reduceIte]

private theorem ts_admittedOrStutter_iff (r r' : m.RState) :
    m.temporalSystem.admittedOrStutter r r' ↔ m.mcModel.admittedOrStutterReduced r r' := by
  unfold TemporalSystem.admittedOrStutter MessageCountRule.Model.admittedOrStutterReduced
  exact or_congr Iff.rfl eq_comm

theorem reducedFairTrace_iff (τ : Nat → m.RState) :
    m.mcModel.ReducedFairTrace τ ↔ m.temporalSystem.ConcreteFairTrace τ := by
  unfold MessageCountRule.Model.ReducedFairTrace TemporalSystem.ConcreteFairTrace
    TemporalSystem.ConcreteAdmittedTrace
  constructor
  · rintro ⟨hinit, hstep, hfair⟩
    refine ⟨⟨hinit, fun n => (m.ts_admittedOrStutter_iff (τ n) (τ (n + 1))).mpr (hstep n)⟩, fun k => ?_⟩
    exact (satisfiesFair_iff_of_equiv (fun n => (m.ts_fairEnabled_iff k (τ n)).symm)
      (fun _ => Iff.rfl)).mp (hfair k)
  · rintro ⟨⟨hinit, hstep⟩, hfair⟩
    refine ⟨hinit, fun n => (m.ts_admittedOrStutter_iff (τ n) (τ (n + 1))).mp (hstep n), fun k => ?_⟩
    exact (satisfiesFair_iff_of_equiv (fun n => m.ts_fairEnabled_iff k (τ n))
      (fun _ => Iff.rfl)).mp (hfair k)

theorem trace_projects (σ : Nat → m.mcModel.ConcreteState)
    (hσ : m.mcModel.ConcreteFairTrace σ) :
    let τ : Nat → QState m.oq := fun n => m.rawProject (σ n)
    let lbl : Nat → StepLabel ActionAtomCount FairCount :=
      fun n => m.temporalSystem.concreteLabel (m.mcModel.project (σ n)) (m.mcModel.project (σ (n + 1)))
    m.temporalSystem.QuotientFairTrace τ lbl ∧
      ∀ φ n, m.mcModel.evalConcreteLtl φ σ n ↔ m.temporalSystem.evalQuotientLtl φ τ lbl n := by
  obtain ⟨hred, hltl1⟩ := m.mcModel.trace_projects σ hσ
  have hts : m.temporalSystem.ConcreteFairTrace (fun n => m.mcModel.project (σ n)) :=
    (m.reducedFairTrace_iff _).mp hred
  obtain ⟨hq, hltl2⟩ := m.temporalSystem.trace_projects (fun n => m.mcModel.project (σ n)) hts
  exact ⟨hq, fun φ n => (hltl1 φ n).trans (hltl2 φ n)⟩

theorem quotient_trace_lifts (τ : Nat → QState m.oq)
    (lbl : Nat → StepLabel ActionAtomCount FairCount)
    (hτ : m.temporalSystem.QuotientFairTrace τ lbl) :
    ∃ σ : Nat → m.mcModel.ConcreteState,
      m.mcModel.ConcreteFairTrace σ ∧
      (∀ n, m.rawProject (σ n) = τ n) ∧
      (∀ φ n, m.mcModel.evalConcreteLtl φ σ n ↔ m.temporalSystem.evalQuotientLtl φ τ lbl n) := by
  obtain ⟨ρ, hρ_ts, hρ_proj, _, hρ_ltl⟩ := m.temporalSystem.quotient_trace_lifts τ lbl hτ
  have hρ_mc : m.mcModel.ReducedFairTrace ρ := (m.reducedFairTrace_iff ρ).mpr hρ_ts
  obtain ⟨σ, hσ_fair, hσ_proj, hσ_ltl⟩ := m.mcModel.reduced_trace_lifts ρ hρ_mc
  refine ⟨σ, hσ_fair, fun n => ?_, fun φ n => (hσ_ltl φ n).trans (hρ_ltl φ n)⟩
  exact (congrArg m.oq.symProject (hσ_proj n)).trans (hρ_proj n)

theorem temporal_optimization_correct (φ : LtlFormula StateAtomCount ActionAtomCount) :
    (∀ σ, m.mcModel.ConcreteFairTrace σ → m.mcModel.evalConcreteLtl φ σ 0) ↔
    (∀ τ lbl, m.temporalSystem.QuotientFairTrace τ lbl → m.temporalSystem.evalQuotientLtl φ τ lbl 0) := by
  have h1 := m.mcModel.temporal_optimization_correct φ
  have h2 := m.temporalSystem.temporal_optimization_correct φ
  refine h1.trans (Iff.trans ?_ h2)
  exact forall_congr' (fun ρ => imp_congr_left (m.reducedFairTrace_iff ρ))

theorem orbit_finite (q : QState m.oq) :
    ∃ orbit_cover : List m.RState, ∀ r', m.oq.symProject r' = q → r' ∈ orbit_cover :=
  m.temporalSystem.orbit_finite q

/-- Two-stage constructive concrete periodic lasso lifting:
a fair quotient lasso over `QState m.oq` unrolls at most `orbit_cover.length`
times into a periodic reduced lasso in `m.RState` (`TemporalSymRule.quotient_lasso_lifts`),
which then lifts via 2-round coordinatewise simulation (`MessageCountRule.reduced_lasso_lifts`)
into a genuine concrete periodic fair lasso in `m.mcModel.ConcreteState`. -/
theorem quotient_lasso_lifts
    (lasso : QuotientLasso m.temporalSystem)
    (hfair : m.temporalSystem.QuotientFairTrace lasso.trace lasso.labels)
    (orbit_cover : List m.RState)
    (hcover : ∀ r', m.oq.symProject r' = lasso.cycleEntry → r' ∈ orbit_cover) :
    ∃ (cl : ConcreteLasso m.mcModel.ConcreteState) (i j : Nat),
      i < j ∧
      j ≤ orbit_cover.length ∧
      cl.prefixLen = lasso.pref.length + i * lasso.cyc.length + (j - i) * lasso.cyc.length ∧
      cl.cycleLen = (j - i) * lasso.cyc.length ∧
      m.mcModel.ConcreteFairTrace cl.trace ∧
      (∀ n, m.rawProject (cl.trace n) = lasso.trace n) ∧
      (∀ φ, m.mcModel.evalConcreteLtl φ cl.trace 0 ↔
        m.temporalSystem.evalQuotientLtl φ lasso.trace lasso.labels 0) := by
  obtain ⟨rl, i, j, hij, hj_le, hrl_pref, hrl_cyc, hrl_fair, hrl_proj, hrl_ltl⟩ :=
    m.temporalSystem.quotient_lasso_lifts lasso hfair orbit_cover hcover
  have hrl_mc : m.mcModel.ReducedFairTrace rl.trace := (m.reducedFairTrace_iff rl.trace).mpr hrl_fair
  let mcLasso : m.mcModel.ReducedLasso := {
    prefixLen := rl.prefixLen
    cycleLen := rl.cycleLen
    cycleLen_pos := rl.cycleLen_pos
    trace := rl.trace
    periodic := rl.periodic
  }
  obtain ⟨cl, hcl_pref, hcl_cyc, hcl_fair, hcl_proj, hcl_ltl⟩ :=
    m.mcModel.reduced_lasso_lifts mcLasso hrl_mc
  refine ⟨cl, i, j, hij, hj_le, ?_, ?_, hcl_fair, fun n => ?_, fun φ => (hcl_ltl φ).trans (hrl_ltl φ)⟩
  · simpa only [mcLasso, hrl_pref, hrl_cyc] using hcl_pref
  · simpa only [mcLasso, hrl_cyc] using hcl_cyc
  · exact (congrArg m.oq.symProject (hcl_proj n)).trans (hrl_proj n)

end SymModel

end
end TlxOptimization.MessageCountSymRule

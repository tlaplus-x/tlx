/- Certified composition of Konnov–Widder sender-anonymous message-counting
projection (`MessageCountCertificate.lean`) with generic recursive equivariant
symmetry (`EquivSymCertificate.lean`, `OrbitQuotient.lean`) and Emerson–Sistla
fair temporal symmetry (`TemporalSymCertificate.lean`, `TemporalSymBridge.lean`)
over one shared concrete source model.

Retained core variables live in `Core := {v : VarId // v ≠ bufVar} → Val sizes A`,
disjoint from the concrete buffer `Idx → Elem → Bool` (Stage 1) and projected
bucket-count map `Idx → Tag → Nat` (Stage 2). `Idx`, tag fields `Tag`, and
unobserved fields `Unobs` are modeled uniformly as equivariant finite domains
(`SymDomSpec` / `DomTuple`) partitioned into symmetric-group factors and fixed
key-free atoms, encoded into nested curried `Val.fn` count maps (`encodeBufCount`)
that commute with `GroupPerm` (`encodeBufCount_rename`).

Stage 1 constructs `MessageCountRule.Model` and reuses `MessageCountRule.stepBufReducedRel`
directly in `stepBufReducedRel_rename`; Stage 2 constructs `OrbitQuotient` and
`TemporalSymRule.TemporalSystem` on `RState = Core × (Idx → Tag → Nat)` and
connects them via `TlxOptimization.compose`, `TlxOptimization.composeConstrained`,
`PipelineRule.liftReachableCertificate`, and `TemporalProjectionRule.TemporalSymBridge`
to prove safety, constrained safety, deadlocks, `orbit_key_equivalent`, LTL verdict
equivalence, finite orbits, and constructive two-stage concrete lasso lifting. -/
set_option autoImplicit false
namespace TlxOptimization.MessageCountSymRule
open TlxOptimization PipelineRule FiniteBag EquivRule TemporalProjectionRule
  MessageCountRule TemporalSymRule
noncomputable section

/-! ### Equivariant Finite Domains & Nested Count-Map Encoding -/

/-- Specification of one equivariant finite domain partitioned into complete
symmetric-group factors selected by `mask` and `fixedCount` key-free atoms. -/
structure SymDomSpec (d : Nat) where
  mask : GroupMask d
  fixedCount : Nat
  fixedAtom : Fin fixedCount → Nat

/-- Element of an equivariant finite domain `spec`. -/
inductive SymDomElem {d : Nat} (sizes : Fin d → Nat) (spec : SymDomSpec d) where
  | sym (g : Fin d) (hg : spec.mask g = true) (k : Fin (sizes g))
  | fixed (i : Fin spec.fixedCount)

instance instDecidableEqSymDomElem {d : Nat} {sizes : Fin d → Nat} {spec : SymDomSpec d} :
    DecidableEq (SymDomElem sizes spec)
  | .sym g1 _ k1, .sym g2 _ k2 =>
      if hg : g1 = g2 then by
        subst hg
        if hk : k1 = k2 then
          exact isTrue (by subst hk; rfl)
        else
          exact isFalse (fun h => by cases h; exact hk rfl)
      else
        isFalse (fun h => by cases h; exact hg rfl)
  | .fixed i1, .fixed i2 =>
      if hi : i1 = i2 then isTrue (by subst hi; rfl)
      else isFalse (fun h => by cases h; exact hi rfl)
  | .sym _ _ _, .fixed _ => isFalse (fun h => by cases h)
  | .fixed _, .sym _ _ _ => isFalse (fun h => by cases h)

def renameSymDomElem {d : Nat} {sizes : Fin d → Nat} {spec : SymDomSpec d}
    (p : GroupPerm sizes) : SymDomElem sizes spec → SymDomElem sizes spec
  | .sym g hg k => .sym g hg ((p g).toFun k)
  | .fixed i => .fixed i

theorem renameSymDomElem_identity {d : Nat} {sizes : Fin d → Nat} {spec : SymDomSpec d} :
    ∀ x : SymDomElem sizes spec, renameSymDomElem GroupPerm.identity x = x
  | .sym _ _ _ => rfl
  | .fixed _ => rfl

theorem renameSymDomElem_then {d : Nat} {sizes : Fin d → Nat} {spec : SymDomSpec d}
    (p q : GroupPerm sizes) :
    ∀ x : SymDomElem sizes spec,
      renameSymDomElem (p.then q) x = renameSymDomElem q (renameSymDomElem p x)
  | .sym _ _ _ => rfl
  | .fixed _ => rfl

theorem renameSymDomElem_inverse {d : Nat} {sizes : Fin d → Nat} {spec : SymDomSpec d}
    (p : GroupPerm sizes) :
    ∀ x : SymDomElem sizes spec,
      renameSymDomElem p.inverse (renameSymDomElem p x) = x
  | .sym g _ k => by
      simp only [renameSymDomElem, GroupPerm.inverse, Permutation.inverse, (p g).left]
  | .fixed _ => rfl

theorem renameSymDomElem_right {d : Nat} {sizes : Fin d → Nat} {spec : SymDomSpec d}
    (p : GroupPerm sizes) :
    ∀ x : SymDomElem sizes spec,
      renameSymDomElem p (renameSymDomElem p.inverse x) = x
  | .sym g _ k => by
      simp only [renameSymDomElem, GroupPerm.inverse, Permutation.inverse, (p g).right]
  | .fixed _ => rfl

theorem renameSymDomElem_inj {d : Nat} {sizes : Fin d → Nat} {spec : SymDomSpec d}
    (p : GroupPerm sizes) {x y : SymDomElem sizes spec}
    (h : renameSymDomElem p x = renameSymDomElem p y) : x = y := by
  have h1 := congrArg (renameSymDomElem p.inverse) h
  rwa [renameSymDomElem_inverse p x, renameSymDomElem_inverse p y] at h1

def symDomElemToVal {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (spec : SymDomSpec d) : SymDomElem sizes spec → Val sizes A
  | .sym g _ k => Val.key ⟨g, k⟩
  | .fixed i => Val.atom (ops.atomVal (spec.fixedAtom i))

theorem symDomElemToVal_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (spec : SymDomSpec d) (p : GroupPerm sizes) :
    ∀ x : SymDomElem sizes spec,
      renameVal p (symDomElemToVal ops spec x) = symDomElemToVal ops spec (renameSymDomElem p x)
  | .sym _ _ _ => rfl
  | .fixed _ => rfl

private def symDomGroupElems {d : Nat} (sizes : Fin d → Nat) (spec : SymDomSpec d) (g : Fin d) :
    List (SymDomElem sizes spec) :=
  if h : spec.mask g = true then
    (List.finRange (sizes g)).map (SymDomElem.sym g h)
  else
    []

private theorem mem_symDomGroupElems {d : Nat} {sizes : Fin d → Nat} {spec : SymDomSpec d}
    {g : Fin d} {x : SymDomElem sizes spec} :
    x ∈ symDomGroupElems sizes spec g ↔
      ∃ (hg : spec.mask g = true) (k : Fin (sizes g)), x = .sym g hg k := by
  unfold symDomGroupElems
  split
  · rename_i h
    rw [List.mem_map]
    constructor
    · rintro ⟨k, _, rfl⟩; exact ⟨h, k, rfl⟩
    · rintro ⟨_, k, rfl⟩; exact ⟨k, List.mem_finRange k, rfl⟩
  · rename_i h
    constructor
    · intro hx; cases hx
    · rintro ⟨hg, _, _⟩; exact False.elim (h hg)

private theorem symDomGroupElems_nodup {d : Nat} (sizes : Fin d → Nat) (spec : SymDomSpec d) (g : Fin d) :
    (symDomGroupElems sizes spec g).Nodup := by
  unfold symDomGroupElems
  split
  · rename_i h
    exact (List.nodup_finRange (sizes g)).map (f := SymDomElem.sym g h) (fun _ _ hne heq => hne (by cases heq; rfl))
  · exact List.nodup_nil

private theorem flatMap_nodup_of_disjoint {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [List.flatMap_cons]
    have hcons := List.nodup_cons.mp hl
    refine List.nodup_append.mpr ⟨hf a (List.mem_cons_self ..), ?_, ?_⟩
    · exact ih hcons.2 (fun b hb => hf b (List.mem_cons_of_mem _ hb))
        (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) hbc)
    · intro x hxa y hy
      rw [List.mem_flatMap] at hy
      rcases hy with ⟨b, hb, hyb⟩
      intro hxy
      subst hxy
      have hab : a ≠ b := fun h => hcons.1 (h ▸ hb)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) hab x hxa hyb

def symDomUniv {d : Nat} (sizes : Fin d → Nat) (spec : SymDomSpec d) : List (SymDomElem sizes spec) :=
  (List.finRange d).flatMap (symDomGroupElems sizes spec) ++
    (List.finRange spec.fixedCount).map SymDomElem.fixed

theorem symDomUniv_nodup {d : Nat} (sizes : Fin d → Nat) (spec : SymDomSpec d) :
    (symDomUniv sizes spec).Nodup := by
  unfold symDomUniv
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · refine flatMap_nodup_of_disjoint (List.nodup_finRange d)
      (fun g _ => symDomGroupElems_nodup sizes spec g) ?_
    intro g1 _ g2 _ hne x hx1 hx2
    rcases mem_symDomGroupElems.mp hx1 with ⟨_, _, rfl⟩
    rcases mem_symDomGroupElems.mp hx2 with ⟨_, _, heq⟩
    cases heq
    exact hne rfl
  · exact (List.nodup_finRange spec.fixedCount).map (f := SymDomElem.fixed) (fun _ _ hne h => hne (by cases h; rfl))
  · intro x hx y hy hxy
    subst hxy
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨g, _, hgx⟩
    rcases mem_symDomGroupElems.mp hgx with ⟨_, _, rfl⟩
    rw [List.mem_map] at hy
    rcases hy with ⟨_, _, hcon⟩
    cases hcon

theorem symDomUniv_complete {d : Nat} (sizes : Fin d → Nat) (spec : SymDomSpec d)
    (x : SymDomElem sizes spec) : x ∈ symDomUniv sizes spec := by
  unfold symDomUniv
  rw [List.mem_append]
  cases x with
  | sym g hg k =>
    left
    rw [List.mem_flatMap]
    exact ⟨g, List.mem_finRange g, mem_symDomGroupElems.mpr ⟨hg, k, rfl⟩⟩
  | fixed i =>
    right
    rw [List.mem_map]
    exact ⟨i, List.mem_finRange i, rfl⟩

/-- Arbitrary finite Cartesian product of equivariant domains (`0..4` tag fields
or `1..16` unobserved fields). -/
def DomTuple {d : Nat} (sizes : Fin d → Nat) : List (SymDomSpec d) → Type
  | [] => PUnit
  | s :: ss => SymDomElem sizes s × DomTuple sizes ss

def decidableEqDomTuple {d : Nat} {sizes : Fin d → Nat} :
    ∀ (specs : List (SymDomSpec d)), DecidableEq (DomTuple sizes specs)
  | [] => fun a b => by cases a; cases b; exact isTrue rfl
  | s :: ss =>
      letI : DecidableEq (DomTuple sizes ss) := decidableEqDomTuple ss
      inferInstanceAs (DecidableEq (SymDomElem sizes s × DomTuple sizes ss))

instance instDecidableEqDomTuple {d : Nat} {sizes : Fin d → Nat} {specs : List (SymDomSpec d)} :
    DecidableEq (DomTuple sizes specs) :=
  decidableEqDomTuple specs

def renameDomTuple {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) :
    ∀ {specs : List (SymDomSpec d)}, DomTuple sizes specs → DomTuple sizes specs
  | [], _ => PUnit.unit
  | _ :: _, (x, xs) => (renameSymDomElem p x, renameDomTuple p xs)

theorem renameDomTuple_identity {d : Nat} {sizes : Fin d → Nat} :
    ∀ {specs : List (SymDomSpec d)} (t : DomTuple sizes specs),
      renameDomTuple GroupPerm.identity t = t
  | [], .unit => rfl
  | _ :: _, (x, xs) =>
      Prod.ext (renameSymDomElem_identity x) (renameDomTuple_identity xs)

theorem renameDomTuple_then {d : Nat} {sizes : Fin d → Nat} (p q : GroupPerm sizes) :
    ∀ {specs : List (SymDomSpec d)} (t : DomTuple sizes specs),
      renameDomTuple (p.then q) t = renameDomTuple q (renameDomTuple p t)
  | [], .unit => rfl
  | _ :: _, (x, xs) =>
      Prod.ext (renameSymDomElem_then p q x) (renameDomTuple_then p q xs)

theorem renameDomTuple_inverse {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) :
    ∀ {specs : List (SymDomSpec d)} (t : DomTuple sizes specs),
      renameDomTuple p.inverse (renameDomTuple p t) = t
  | [], .unit => rfl
  | _ :: _, (x, xs) =>
      Prod.ext (renameSymDomElem_inverse p x) (renameDomTuple_inverse p xs)

theorem renameDomTuple_right {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) :
    ∀ {specs : List (SymDomSpec d)} (t : DomTuple sizes specs),
      renameDomTuple p (renameDomTuple p.inverse t) = t
  | [], .unit => rfl
  | _ :: _, (x, xs) =>
      Prod.ext (renameSymDomElem_right p x) (renameDomTuple_right p xs)

theorem renameDomTuple_inj {d : Nat} {sizes : Fin d → Nat} {specs : List (SymDomSpec d)}
    (p : GroupPerm sizes) {x y : DomTuple sizes specs}
    (h : renameDomTuple p x = renameDomTuple p y) : x = y := by
  have h1 := congrArg (renameDomTuple p.inverse) h
  rwa [renameDomTuple_inverse p x, renameDomTuple_inverse p y] at h1

def domTupleUniv {d : Nat} (sizes : Fin d → Nat) :
    ∀ (specs : List (SymDomSpec d)), List (DomTuple sizes specs)
  | [] => [PUnit.unit]
  | s :: ss => prodList (symDomUniv sizes s) (domTupleUniv sizes ss)

theorem domTupleUniv_nodup {d : Nat} (sizes : Fin d → Nat) :
    ∀ (specs : List (SymDomSpec d)), (domTupleUniv sizes specs).Nodup
  | [] => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | s :: ss => prodList_nodup (symDomUniv_nodup sizes s) (domTupleUniv_nodup sizes ss)

theorem domTupleUniv_complete {d : Nat} (sizes : Fin d → Nat) :
    ∀ (specs : List (SymDomSpec d)) (t : DomTuple sizes specs), t ∈ domTupleUniv sizes specs
  | [], .unit => List.mem_singleton.mpr rfl
  | s :: ss, (x, xs) =>
      mem_prodList.mpr ⟨symDomUniv_complete sizes s x, domTupleUniv_complete sizes ss xs⟩

def domTupleToVals {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) :
    ∀ (specs : List (SymDomSpec d)), DomTuple sizes specs → List (Val sizes A)
  | [], _ => []
  | s :: ss, (x, xs) => symDomElemToVal ops s x :: domTupleToVals ops ss xs

theorem domTupleToVals_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (p : GroupPerm sizes) :
    ∀ (specs : List (SymDomSpec d)) (t : DomTuple sizes specs),
      domTupleToVals ops specs (renameDomTuple p t) = (domTupleToVals ops specs t).map (renameVal p)
  | [], _ => rfl
  | s :: ss, (x, xs) => by
      simp only [renameDomTuple, domTupleToVals, List.map_cons,
        symDomElemToVal_rename, domTupleToVals_rename ops p ss xs]

/-- Nested curried `Val.fn` encoding of a per-tag bucket-count function
`DomTuple sizes specs → Nat` matching `build_msg_count_view` (`Cardinality`
scalar for 0 tags, curried functions for `>= 1` tags). -/
def encodeTagCount {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) :
    ∀ (specs : List (SymDomSpec d)), (DomTuple sizes specs → Nat) → Val sizes A
  | [], f => Val.atom (HasNatAtom.natAtom (f PUnit.unit))
  | s :: ss, f =>
      Val.fn ((symDomUniv sizes s).map fun x =>
        (symDomElemToVal ops s x, encodeTagCount ops ss (fun xs => f (x, xs))))

theorem encodeTagCount_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (p : GroupPerm sizes) :
    ∀ (specs : List (SymDomSpec d)) (f : DomTuple sizes specs → Nat),
      renameVal p (encodeTagCount ops specs f) =
        encodeTagCount ops specs (fun t => f (renameDomTuple p.inverse t))
  | [], f => Val.rename_atom p (HasNatAtom.natAtom (f PUnit.unit))
  | s :: ss, f => by
      simp only [encodeTagCount, Val.rename_fn, List.map_map]
      rw [Val.fn_eq_iff]
      intro kv
      simp only [List.mem_map, Function.comp_def]
      constructor
      · rintro ⟨x, _, rfl⟩
        refine ⟨renameSymDomElem p x, symDomUniv_complete sizes s _, ?_⟩
        apply Prod.ext
        · exact (symDomElemToVal_rename ops s p x).symm
        · rw [encodeTagCount_rename ops p ss (fun xs => f (x, xs))]
          apply congrArg (encodeTagCount ops ss)
          funext xs
          simp only [renameDomTuple, renameSymDomElem_inverse p x]
      · rintro ⟨y, _, rfl⟩
        refine ⟨renameSymDomElem p.inverse y, symDomUniv_complete sizes s _, ?_⟩
        apply Prod.ext
        · rw [symDomElemToVal_rename ops s p, renameSymDomElem_right p y]
        · rw [encodeTagCount_rename ops p ss]
          rfl

/-- Whether the message buffer is a scalar set (`SUBSET Elem`, indexed by a
fixed dummy coordinate `fi`) or an indexed map (`[Idx -> SUBSET Elem]`). -/
inductive BufEncoding (d : Nat) (idxSpec : SymDomSpec d) where
  | scalar (fi : Fin idxSpec.fixedCount)
  | indexed

/-- Encode an entire reduced buffer count map `Idx → Tag → Nat` as an
`EquivRule.Val` matching `build_msg_count_view`. -/
def encodeBufCount {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (idxSpec : SymDomSpec d) (enc : BufEncoding d idxSpec)
    (tagSpecs : List (SymDomSpec d))
    (cnt : SymDomElem sizes idxSpec → DomTuple sizes tagSpecs → Nat) : Val sizes A :=
  match enc with
  | .scalar fi => encodeTagCount ops tagSpecs (cnt (.fixed fi))
  | .indexed =>
      Val.fn ((symDomUniv sizes idxSpec).map fun i =>
        (symDomElemToVal ops idxSpec i, encodeTagCount ops tagSpecs (cnt i)))

theorem encodeBufCount_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (idxSpec : SymDomSpec d) (enc : BufEncoding d idxSpec)
    (tagSpecs : List (SymDomSpec d)) (p : GroupPerm sizes)
    (cnt : SymDomElem sizes idxSpec → DomTuple sizes tagSpecs → Nat) :
    renameVal p (encodeBufCount ops idxSpec enc tagSpecs cnt) =
      encodeBufCount ops idxSpec enc tagSpecs
        (fun i t => cnt (renameSymDomElem p.inverse i) (renameDomTuple p.inverse t)) := by
  cases enc with
  | scalar fi =>
    simp only [encodeBufCount, renameSymDomElem]
    exact encodeTagCount_rename ops p tagSpecs (cnt (.fixed fi))
  | indexed =>
    simp only [encodeBufCount, Val.rename_fn, List.map_map]
    rw [Val.fn_eq_iff]
    intro kv
    simp only [List.mem_map, Function.comp_def]
    constructor
    · rintro ⟨i, _, rfl⟩
      refine ⟨renameSymDomElem p i, symDomUniv_complete sizes idxSpec _, ?_⟩
      apply Prod.ext
      · exact (symDomElemToVal_rename ops idxSpec p i).symm
      · rw [encodeTagCount_rename ops p tagSpecs (cnt i)]
        apply congrArg (encodeTagCount ops tagSpecs)
        funext t
        rw [renameSymDomElem_inverse p i]
    · rintro ⟨j, _, rfl⟩
      refine ⟨renameSymDomElem p.inverse j, symDomUniv_complete sizes idxSpec _, ?_⟩
      apply Prod.ext
      · rw [symDomElemToVal_rename ops idxSpec p, renameSymDomElem_right p j]
      · exact encodeTagCount_rename ops p tagSpecs (cnt (renameSymDomElem p.inverse j))

/-- Metadata mapping one concrete element field (record field or tuple slot) to
its position in either `tagSpecs` (`isTag = true`) or `unobsSpecs` (`false`). -/
structure ElemFieldSpec where
  isTag : Bool
  fieldIdx : Nat
  nameAtom : Nat

private theorem getD_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (d : α), (xs.map f).getD i (f d) = f (xs.getD i d)
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, d => getD_map f xs i d

def elemToVal {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (tagSpecs unobsSpecs : List (SymDomSpec d))
    (isRecord : Bool) (fields : List ElemFieldSpec)
    (e : DomTuple sizes tagSpecs × DomTuple sizes unobsSpecs) : Val sizes A :=
  let tVals := domTupleToVals ops tagSpecs e.1
  let uVals := domTupleToVals ops unobsSpecs e.2
  let pick (f : ElemFieldSpec) : Val sizes A :=
    (if f.isTag then tVals else uVals).getD f.fieldIdx Val.err
  if isRecord then
    Val.fn (fields.map fun f => (Val.atom (ops.atomVal f.nameAtom), pick f))
  else
    Val.seq (fields.map pick)

theorem elemToVal_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (tagSpecs unobsSpecs : List (SymDomSpec d))
    (isRecord : Bool) (fields : List ElemFieldSpec) (p : GroupPerm sizes)
    (e : DomTuple sizes tagSpecs × DomTuple sizes unobsSpecs) :
    elemToVal ops tagSpecs unobsSpecs isRecord fields
        (renameDomTuple p e.1, renameDomTuple p e.2) =
      renameVal p (elemToVal ops tagSpecs unobsSpecs isRecord fields e) := by
  unfold elemToVal
  have hpick : ∀ f : ElemFieldSpec,
      (if f.isTag then domTupleToVals ops tagSpecs (renameDomTuple p e.1)
       else domTupleToVals ops unobsSpecs (renameDomTuple p e.2)).getD f.fieldIdx Val.err =
      renameVal p ((if f.isTag then domTupleToVals ops tagSpecs e.1
                    else domTupleToVals ops unobsSpecs e.2).getD f.fieldIdx Val.err) := by
    intro f
    cases f.isTag
    · simp only [Bool.false_eq_true, ↓reduceIte, domTupleToVals_rename]
      have h := getD_map (renameVal p) (domTupleToVals ops unobsSpecs e.2) f.fieldIdx Val.err
      rwa [Val.rename_err p] at h
    · simp only [↓reduceIte, domTupleToVals_rename]
      have h := getD_map (renameVal p) (domTupleToVals ops tagSpecs e.1) f.fieldIdx Val.err
      rwa [Val.rename_err p] at h
  cases isRecord with
  | true =>
    simp only [↓reduceIte, Val.rename_fn, List.map_map]
    congr 1
    apply List.map_congr_left
    intro f _
    simp only [Function.comp_def, Val.rename_atom, hpick f]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Val.rename_seq, List.map_map]
    congr 1
    apply List.map_congr_left
    intro f _
    simp only [Function.comp_def, hpick f]

/-! ### Equivariance of `MessageCountRule` Reduced Relations (`CODE-08` Reuse) -/

theorem initBufReducedRel_rename {Idx Tag : Type}
    (kind : InitBufKind)
    (ri riInv : Idx → Idx) (hri_l : ∀ i, riInv (ri i) = i)
    (rt rtInv : Tag → Tag) (hrt_l : ∀ t, rtInv (rt t) = t)
    (poolCnt : Tag → Nat) (cnt : Idx → Tag → Nat) :
    initBufReducedRel kind (fun t => poolCnt (rtInv t)) (fun i t => cnt (riInv i) (rtInv t)) ↔
      initBufReducedRel kind poolCnt cnt := by
  cases kind with
  | empty =>
    constructor
    · intro h i t; have h1 := h (ri i) (rt t); dsimp only at h1; rwa [hri_l, hrt_l] at h1
    · intro h i t; exact h (riInv i) (rtInv t)
  | eqPool =>
    constructor
    · intro h i t; have h1 := h (ri i) (rt t); dsimp only at h1; rwa [hri_l, hrt_l] at h1
    · intro h i t; exact h (riInv i) (rtInv t)
  | subsetPool =>
    constructor
    · intro h i t; have h1 := h (ri i) (rt t); dsimp only at h1; rwa [hri_l, hrt_l] at h1
    · intro h i t; exact h (riInv i) (rtInv t)

private theorem fn_rename_eq_iff {α : Type} (f g : α → α)
    (hfl : ∀ x, g (f x) = x)
    {β : Type} (u v : α → β) :
    (fun x => u (g x)) = (fun x => v (g x)) ↔ u = v := by
  constructor
  · intro h; funext x; have := congrFun h (f x); rwa [hfl] at this
  · intro h; rw [h]

private theorem incBucket_rename {Tag : Type} [DecidableEq Tag]
    (rt rtInv : Tag → Tag) (hrt_l : ∀ t, rtInv (rt t) = t) (hrt_r : ∀ t, rt (rtInv t) = t)
    (c : Tag → Nat) (k : Tag) :
    incBucket (fun t => c (rtInv t)) (rt k) = fun t => incBucket c k (rtInv t) := by
  funext t
  unfold incBucket
  by_cases h : t = rt k
  · subst h; simp only [hrt_l, ↓reduceIte]
  · have h' : rtInv t ≠ k := fun heq => h (by rw [← heq, hrt_r])
    simp only [h, h', ↓reduceIte]

/-- Direct equivariance of `MessageCountRule.stepBufReducedRel` under arbitrary
bijections on `Idx` and `Tag` (zero duplicated `StepBufKind` matching). -/
theorem stepBufReducedRel_rename {Idx Tag : Type} [DecidableEq Idx] [DecidableEq Tag]
    (kind : StepBufKind)
    (ri riInv : Idx → Idx) (hri_l : ∀ i, riInv (ri i) = i) (hri_r : ∀ i, ri (riInv i) = i)
    (rt rtInv : Tag → Tag) (hrt_l : ∀ t, rtInv (rt t) = t) (hrt_r : ∀ t, rt (rtInv t) = t)
    (poolPre poolPost : Tag → Nat)
    (ix : Idx) (k : Tag) (subsetMask : Tag → Bool)
    (pre post : Idx → Tag → Nat) :
    stepBufReducedRel kind (fun t => poolPre (rtInv t)) (fun t => poolPost (rtInv t))
      (ri ix) (rt k) (fun t => subsetMask (rtInv t))
      (fun i t => pre (riInv i) (rtInv t)) (fun i t => post (riInv i) (rtInv t)) ↔
    stepBufReducedRel kind poolPre poolPost ix k subsetMask pre post := by
  have hother :
      (∀ j, j ≠ ri ix → (fun t => post (riInv j) (rtInv t)) = (fun t => pre (riInv j) (rtInv t))) ↔
      (∀ j, j ≠ ix → post j = pre j) := by
    constructor
    · intro h j hj
      have hj' : ri j ≠ ri ix := fun heq => hj (by have := congrArg riInv heq; rwa [hri_l, hri_l] at this)
      have h1 := h (ri j) hj'
      rw [hri_l] at h1
      exact (fn_rename_eq_iff rt rtInv hrt_l (post j) (pre j)).mp h1
    · intro h j hj
      have hj' : riInv j ≠ ix := fun heq => hj (by rw [← heq, hri_r])
      exact (fn_rename_eq_iff rt rtInv hrt_l (post (riInv j)) (pre (riInv j))).mpr (h (riInv j) hj')
  cases kind with
  | frame =>
    simp only [stepBufReducedRel]
    constructor
    · intro h; funext i t
      have := congrFun (congrFun h (ri i)) (rt t)
      rwa [hri_l, hrt_l] at this
    · intro h; rw [h]
  | insertFresh fromPost =>
    simp only [stepBufReducedRel, hri_l, hrt_l, incBucket_rename rt rtInv hrt_l hrt_r]
    have hsrc : (if fromPost then (fun t => poolPost (rtInv t)) else (fun t => poolPre (rtInv t))) (rt k) =
        (if fromPost then poolPost else poolPre) k := by
      cases fromPost <;> simp [hrt_l]
    rw [hsrc]
    exact and_congr Iff.rfl (and_congr (fn_rename_eq_iff rt rtInv hrt_l _ _) hother)
  | insertAny fromPost =>
    simp only [stepBufReducedRel, hri_l, hrt_l, incBucket_rename rt rtInv hrt_l hrt_r]
    have hsrc : (if fromPost then (fun t => poolPost (rtInv t)) else (fun t => poolPre (rtInv t))) (rt k) =
        (if fromPost then poolPost else poolPre) k := by
      cases fromPost <;> simp [hrt_l]
    rw [hsrc]
    exact and_congr
      (or_congr
        (and_congr Iff.rfl (fn_rename_eq_iff rt rtInv hrt_l _ _))
        (and_congr Iff.rfl (fn_rename_eq_iff rt rtInv hrt_l _ _)))
      hother
  | insertSubset fromPost =>
    simp only [stepBufReducedRel, hri_l]
    refine and_congr ?_ hother
    have hsrc : ∀ t, (if fromPost then (fun u => poolPost (rtInv u)) else (fun u => poolPre (rtInv u))) t =
        (if fromPost then poolPost else poolPre) (rtInv t) := by
      intro t; cases fromPost <;> rfl
    constructor
    · intro h t
      have h1 := h (rt t)
      rw [hsrc, hrt_l] at h1
      exact h1
    · intro h t
      rw [hsrc]
      exact h (rtInv t)
  | resetIdx mode =>
    simp only [stepBufReducedRel, hri_l]
    refine and_congr ?_ hother
    cases mode with
    | empty =>
      constructor
      · intro h t; have := h (rt t); rwa [hrt_l] at this
      · intro h t; exact h (rtInv t)
    | eqPool =>
      constructor
      · intro h t; have := h (rt t); rwa [hrt_l] at this
      · intro h t; exact h (rtInv t)
    | subsetPool =>
      constructor
      · intro h t; have := h (rt t); rwa [hrt_l] at this
      · intro h t; exact h (rtInv t)
  | resetAll mode =>
    simp only [stepBufReducedRel]
    cases mode with
    | empty =>
      constructor
      · intro h j t; have := h (ri j) (rt t); rwa [hri_l, hrt_l] at this
      · intro h j t; exact h (riInv j) (rtInv t)
    | eqPool =>
      constructor
      · intro h j t; have := h (ri j) (rt t); rwa [hri_l, hrt_l] at this
      · intro h j t; exact h (riInv j) (rtInv t)
    | subsetPool =>
      constructor
      · intro h j t; have := h (ri j) (rt t); rwa [hri_l, hrt_l] at this
      · intro h j t; exact h (riInv j) (rtInv t)
  | invalid => exact Iff.rfl

/-! ### Equivariant Action & Fairness Specifications (`ActionAtomSpec` / `FairActionSpec`) -/

/-- Equivariant bare-buffer subscript specification: only `.none`, `.whole`, or
fixed (unmoved) indices are `G`-invariant. -/
inductive SymBufSub {d : Nat} (idxSpec : SymDomSpec d) where
  | none
  | whole
  | fixedIndices (ixs : List (Fin idxSpec.fixedCount))

def SymBufSub.isActive {d : Nat} {idxSpec : SymDomSpec d} : SymBufSub idxSpec → Bool
  | .none => false
  | .whole => true
  | .fixedIndices [] => false
  | .fixedIndices (_ :: _) => true

def SymBufSub.toBufSubKind {d : Nat} {sizes : Fin d → Nat} {idxSpec : SymDomSpec d} :
    SymBufSub idxSpec → BufSubKind (SymDomElem sizes idxSpec)
  | .none => .none
  | .whole => .whole
  | .fixedIndices ixs => .indices (ixs.map SymDomElem.fixed)

theorem SymBufSub.toBufSubKind_isActive {d : Nat} {sizes : Fin d → Nat} {idxSpec : SymDomSpec d} :
    ∀ s : SymBufSub idxSpec, (s.toBufSubKind (sizes := sizes)).isActive = s.isActive
  | .none => rfl
  | .whole => rfl
  | .fixedIndices [] => rfl
  | .fixedIndices (_ :: _) => rfl

/-- Shared equivariant action/fairness specification for both temporal action
atoms (`ActionAtomSpec`) and `WF`/`SF` fairness obligations (`FairActionSpec`). -/
inductive SymActionSpec (d : Nat) (V : Type) (idxSpec : SymDomSpec d) where
  | form (act : Form d V)
  | angle (act : Form d V) (coreSub : Form d V) (bufSub : SymBufSub idxSpec)

def SymActionSpec.actForm {d : Nat} {V : Type} {idxSpec : SymDomSpec d} :
    SymActionSpec d V idxSpec → Form d V
  | .form a => a
  | .angle a _ _ => a

def SymActionSpec.coreSubForm {d : Nat} {V : Type} {idxSpec : SymDomSpec d} :
    SymActionSpec d V idxSpec → Form d V
  | .form _ => Form.truth true
  | .angle _ sub _ => sub

def SymActionSpec.bufSub {d : Nat} {V : Type} {idxSpec : SymDomSpec d} :
    SymActionSpec d V idxSpec → SymBufSub idxSpec
  | .form _ => .none
  | .angle _ _ b => b

def SymActionSpec.effectiveAction {d : Nat} {V : Type} {idxSpec : SymDomSpec d} :
    SymActionSpec d V idxSpec → Form d V
  | .form a => a
  | .angle a sub b => if b.isActive then a else Form.conj a sub

/-- Equivariant fairness enabledness IR. -/
inductive FairEnabledIr (d : Nat) (V : Type) where
  | graphStep
  | stateForm (f : Form d V)
  | rawActionForm (f : Form d V)

def FairEnabledIr.isGraph {d : Nat} {V : Type} : FairEnabledIr d V → Bool
  | .graphStep => true
  | .stateForm _ | .rawActionForm _ => false

/-! ### Composed `MessageCountSymRule.Model` -/

/-- Unified equivariant message-counting model composing `MessageCountRule`
with `OrbitQuotient` and `TemporalSymRule.TemporalSystem` (via `TemporalSymBridge`). -/
structure Model (d : Nat) (sizes : Fin d → Nat) (VarId : Type) [DecidableEq VarId]
    (InitCount StepCount : Nat) (A : Type) [HasNatAtom A] where
  ops : AtomOps A
  bufVar : VarId
  idxSpec : SymDomSpec d
  bufEncoding : BufEncoding d idxSpec
  tagSpecs : List (SymDomSpec d)
  unobsSpecs : List (SymDomSpec d)
  elemIsRecord : Bool
  elemFields : List ElemFieldSpec
  poolExpr : Expr d VarId
  initBuf : Fin InitCount → InitBufKind
  initBounds : Fin InitCount → List (SetPred d VarId)
  initGuard : Fin InitCount → Form d VarId
  stepBuf : Fin StepCount → StepBufKind
  poolMono : Fin StepCount → Bool
  stepValid : ∀ sb : Fin StepCount, stepOk (stepBuf sb) (poolMono sb) = true
  stepBounds : Fin StepCount → List (SetPred d VarId)
  stepGuard : Fin StepCount → Form d VarId
  stepUsesIdx : Fin StepCount → Bool
  stepIdxExpr : Fin StepCount → Expr d VarId
  stepTagFilter : Fin StepCount → Form d VarId
  stepSubsetFilter : Fin StepCount → Form d VarId
  obsForm : Form d VarId
  initObsForm : Form d VarId := Form.truth true
  constraintForm : Form d VarId := Form.truth true
  actionConstraintForm : Form d VarId := Form.truth true
  actionObsForm : Form d VarId := Form.truth true
  stateAtomCount : Nat := 0
  actionAtomCount : Nat := 0
  fairCount : Nat := 0
  stateAtomForm : Fin stateAtomCount → StateAtomForm d VarId := fun _ => .pred (Form.truth true)
  actionAtomSpec : Fin actionAtomCount → SymActionSpec d VarId idxSpec := fun _ => .form (Form.truth true)
  actionAtomBufEqOk : ∀ (j : Fin actionAtomCount) (sb : Fin StepCount),
    (actionAtomSpec j).bufSub.isActive = true → stepBufPreservesBufEq (stepBuf sb) (poolMono sb) = true := by
    intro _ _ h; cases h
  fairStrong : Fin fairCount → Bool := fun _ => false
  fairSpec : Fin fairCount → SymActionSpec d VarId idxSpec := fun _ => .form (Form.truth true)
  fairEnabledIr : Fin fairCount → FairEnabledIr d VarId := fun _ => .graphStep
  fairBufEqOk : ∀ (k : Fin fairCount) (sb : Fin StepCount),
    (fairSpec k).bufSub.isActive = true → stepBufPreservesBufEq (stepBuf sb) (poolMono sb) = true := by
    intro _ _ h; cases h

namespace Model
variable {d : Nat} {sizes : Fin d → Nat} {VarId : Type} [DecidableEq VarId]
variable {InitCount StepCount : Nat} {A : Type} [HasNatAtom A]
variable (m : Model d sizes VarId InitCount StepCount A)

abbrev Core := { v : VarId // v ≠ m.bufVar } → Val sizes A
abbrev Idx := SymDomElem sizes m.idxSpec
abbrev Tag := DomTuple sizes m.tagSpecs
abbrev Unobs := DomTuple sizes m.unobsSpecs
abbrev Elem := m.Tag × m.Unobs
abbrev CountMap := m.Idx → m.Tag → Nat
abbrev Witness := List (Val sizes A) × m.Idx × m.Tag

def zeroCount : m.CountMap := fun _ _ => 0

def renameCore (p : GroupPerm sizes) (c : m.Core) : m.Core :=
  fun v => renameVal p (c v)

def renameIdx (p : GroupPerm sizes) (i : m.Idx) : m.Idx :=
  renameSymDomElem p i

def renameTag (p : GroupPerm sizes) (t : m.Tag) : m.Tag :=
  renameDomTuple p t

def renameUnobs (p : GroupPerm sizes) (u : m.Unobs) : m.Unobs :=
  renameDomTuple p u

def renameElem (p : GroupPerm sizes) (e : m.Elem) : m.Elem :=
  (m.renameTag p e.1, m.renameUnobs p e.2)

def renameCountMap (p : GroupPerm sizes) (cnt : m.CountMap) : m.CountMap :=
  fun i t => cnt (m.renameIdx p.inverse i) (m.renameTag p.inverse t)

def renameW (p : GroupPerm sizes) (w : m.Witness) : m.Witness :=
  (w.1.map (renameVal p), m.renameIdx p w.2.1, m.renameTag p w.2.2)

theorem renameCore_identity (c : m.Core) : m.renameCore GroupPerm.identity c = c := by
  funext v; exact renameVal_identity (c v)

theorem renameCore_then (p q : GroupPerm sizes) (c : m.Core) :
    m.renameCore (p.then q) c = m.renameCore q (m.renameCore p c) := by
  funext v; exact renameVal_then p q (c v)

theorem renameCore_inverse (p : GroupPerm sizes) (c : m.Core) :
    m.renameCore p.inverse (m.renameCore p c) = c := by
  funext v; exact renameVal_inverse p (c v)

theorem renameCore_right (p : GroupPerm sizes) (c : m.Core) :
    m.renameCore p (m.renameCore p.inverse c) = c := by
  funext v; exact renameVal_right p (c v)

theorem renameCountMap_identity (cnt : m.CountMap) :
    m.renameCountMap GroupPerm.identity cnt = cnt := by
  funext i t
  change cnt (renameSymDomElem GroupPerm.identity.inverse i) (renameDomTuple GroupPerm.identity.inverse t) = cnt i t
  have hi : GroupPerm.identity.inverse = (GroupPerm.identity : GroupPerm sizes) := rfl
  rw [hi, renameSymDomElem_identity, renameDomTuple_identity]

theorem renameCountMap_then (p q : GroupPerm sizes) (cnt : m.CountMap) :
    m.renameCountMap (p.then q) cnt = m.renameCountMap q (m.renameCountMap p cnt) := by
  funext i t
  have hinv : (p.then q).inverse = q.inverse.then p.inverse := rfl
  change cnt (renameSymDomElem (p.then q).inverse i) (renameDomTuple (p.then q).inverse t) =
    cnt (renameSymDomElem p.inverse (renameSymDomElem q.inverse i))
        (renameDomTuple p.inverse (renameDomTuple q.inverse t))
  rw [hinv, renameSymDomElem_then, renameDomTuple_then]

theorem renameCountMap_inverse (p : GroupPerm sizes) (cnt : m.CountMap) :
    m.renameCountMap p.inverse (m.renameCountMap p cnt) = cnt := by
  rw [← m.renameCountMap_then p p.inverse cnt, GroupPerm.then_inverse]
  exact m.renameCountMap_identity cnt

theorem renameCountMap_right (p : GroupPerm sizes) (cnt : m.CountMap) :
    m.renameCountMap p (m.renameCountMap p.inverse cnt) = cnt := by
  have h1 := m.renameCountMap_inverse p.inverse cnt
  have h2 : p.inverse.inverse = p := rfl
  rwa [h2] at h1

theorem renameCountMap_inj (p : GroupPerm sizes) {a b : m.CountMap}
    (h : m.renameCountMap p a = m.renameCountMap p b) : a = b := by
  have h1 := congrArg (m.renameCountMap p.inverse) h
  rwa [m.renameCountMap_inverse p a, m.renameCountMap_inverse p b] at h1

theorem renameCountMap_zero (p : GroupPerm sizes) :
    m.renameCountMap p m.zeroCount = m.zeroCount := rfl

theorem renameW_inverse (p : GroupPerm sizes) (w : m.Witness) :
    m.renameW p.inverse (m.renameW p w) = w := by
  rcases w with ⟨vals, ix, tg⟩
  refine Prod.ext ?_ (Prod.ext (renameSymDomElem_inverse p ix) (renameDomTuple_inverse p tg))
  dsimp only [renameW]
  have h : (fun v : Val sizes A => renameVal p.inverse (renameVal p v)) = id := funext (renameVal_inverse p)
  exact (List.map_map ..).symm ▸ (by simp only [Function.comp_def, h, List.map_id])

theorem renameW_right (p : GroupPerm sizes) (w : m.Witness) :
    m.renameW p (m.renameW p.inverse w) = w := by
  have h1 := m.renameW_inverse p.inverse w
  have h2 : p.inverse.inverse = p := rfl
  rwa [h2] at h1

/-- Assemble an `EquivRule.State VarId sizes A` from disjoint core variables
`c` and count-map projection `cnt` (at `m.bufVar`). -/
def stateOf (c : m.Core) (cnt : m.CountMap) : EquivRule.State VarId sizes A :=
  fun v =>
    if h : v = m.bufVar then
      encodeBufCount m.ops m.idxSpec m.bufEncoding m.tagSpecs cnt
    else
      c ⟨v, h⟩

theorem stateOf_rename (p : GroupPerm sizes) (c : m.Core) (cnt : m.CountMap) :
    m.stateOf (m.renameCore p c) (m.renameCountMap p cnt) =
      renameState p (m.stateOf c cnt) := by
  funext v
  unfold stateOf renameState renameCore
  by_cases h : v = m.bufVar
  · simp only [h, ↓reduceDIte]
    exact (encodeBufCount_rename m.ops m.idxSpec m.bufEncoding m.tagSpecs p cnt).symm
  · simp only [h, ↓reduceDIte]

theorem stateOf_rename_zero (p : GroupPerm sizes) (c : m.Core) :
    m.stateOf (m.renameCore p c) m.zeroCount =
      renameState p (m.stateOf c m.zeroCount) := by
  rw [← m.renameCountMap_zero p]
  exact m.stateOf_rename p c m.zeroCount

def elemUniv : List m.Elem :=
  prodList (domTupleUniv sizes m.tagSpecs) (domTupleUniv sizes m.unobsSpecs)

theorem elemUniv_nodup : m.elemUniv.Nodup :=
  prodList_nodup (domTupleUniv_nodup sizes m.tagSpecs) (domTupleUniv_nodup sizes m.unobsSpecs)

theorem elemUniv_complete (e : m.Elem) : e ∈ m.elemUniv :=
  mem_prodList.mpr ⟨domTupleUniv_complete sizes m.tagSpecs e.1, domTupleUniv_complete sizes m.unobsSpecs e.2⟩

def elemVal (e : m.Elem) : Val sizes A :=
  elemToVal m.ops m.tagSpecs m.unobsSpecs m.elemIsRecord m.elemFields e

theorem elemVal_rename (p : GroupPerm sizes) (e : m.Elem) :
    m.elemVal (m.renameElem p e) = renameVal p (m.elemVal e) :=
  elemToVal_rename m.ops m.tagSpecs m.unobsSpecs m.elemIsRecord m.elemFields p e

def pool (c : m.Core) (e : m.Elem) : Bool :=
  @decide (Val.mem (m.elemVal e)
    (evalExpr m.ops (m.stateOf c m.zeroCount) (m.stateOf c m.zeroCount) emptyEnv m.poolExpr))
    (Classical.propDecidable _)

theorem pool_rename (p : GroupPerm sizes) (c : m.Core) (e : m.Elem) :
    m.pool (m.renameCore p c) (m.renameElem p e) = m.pool c e := by
  unfold pool
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [m.elemVal_rename p e, m.stateOf_rename_zero p c, ← renameEnv_empty p, evalExpr_equivariant]
  exact Val.mem_rename p _ _

def stepSubsetMask (sb : Fin StepCount) (c : m.Core) (w : m.Witness) (tg : m.Tag) : Bool :=
  @decide (evalForm m.ops (m.stateOf c m.zeroCount) (m.stateOf c m.zeroCount)
    (pushList (pushList emptyEnv w.1) (domTupleToVals m.ops m.tagSpecs tg))
    (m.stepSubsetFilter sb))
    (Classical.propDecidable _)

theorem stepSubsetMask_rename (p : GroupPerm sizes) (sb : Fin StepCount)
    (c : m.Core) (w : m.Witness) (tg : m.Tag) :
    m.stepSubsetMask sb (m.renameCore p c) (m.renameW p w) (m.renameTag p tg) =
      m.stepSubsetMask sb c w tg := by
  unfold stepSubsetMask
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  dsimp only [renameW, renameTag]
  rw [m.stateOf_rename_zero p c, domTupleToVals_rename m.ops p m.tagSpecs tg]
  have h := evalForm_equivariant p m.ops (m.stateOf c m.zeroCount) (m.stateOf c m.zeroCount)
    (pushList (pushList emptyEnv w.1) (domTupleToVals m.ops m.tagSpecs tg)) (m.stepSubsetFilter sb)
  rwa [renameEnv_pushList, renameEnv_pushList, renameEnv_empty] at h

def evalStateAtom (i : Fin m.stateAtomCount) (c : m.Core) (cnt : m.CountMap) : Prop :=
  match m.stateAtomForm i with
  | .pred f => evalForm m.ops (m.stateOf c cnt) (m.stateOf c cnt) emptyEnv f
  | .enabled a =>
      ∃ (c' : m.Core) (cnt' : m.CountMap),
        evalForm m.ops (m.stateOf c cnt) (m.stateOf c' cnt') emptyEnv a

theorem evalStateAtom_rename (p : GroupPerm sizes) (i : Fin m.stateAtomCount)
    (c : m.Core) (cnt : m.CountMap) :
    m.evalStateAtom i (m.renameCore p c) (m.renameCountMap p cnt) ↔
      m.evalStateAtom i c cnt := by
  unfold evalStateAtom
  cases hf : m.stateAtomForm i with
  | pred f =>
    rw [m.stateOf_rename p c cnt, ← renameEnv_empty p]
    exact evalForm_equivariant p m.ops _ _ _ f
  | enabled a =>
    rw [m.stateOf_rename p c cnt]
    constructor
    · rintro ⟨c', cnt', h⟩
      refine ⟨m.renameCore p.inverse c', m.renameCountMap p.inverse cnt', ?_⟩
      have hc' := m.stateOf_rename p (m.renameCore p.inverse c') (m.renameCountMap p.inverse cnt')
      rw [m.renameCore_right p c', m.renameCountMap_right p cnt'] at hc'
      rw [hc', ← renameEnv_empty p] at h
      exact (evalForm_equivariant p m.ops _ _ _ a).mp h
    · rintro ⟨c', cnt', h⟩
      refine ⟨m.renameCore p c', m.renameCountMap p cnt', ?_⟩
      rw [m.stateOf_rename p c' cnt', ← renameEnv_empty p]
      exact (evalForm_equivariant p m.ops _ _ _ a).mpr h

def evalFairRawEnabled (k : Fin m.fairCount) (c : m.Core) (cnt : m.CountMap) : Prop :=
  match m.fairEnabledIr k with
  | .graphStep => True
  | .stateForm f => evalForm m.ops (m.stateOf c cnt) (m.stateOf c cnt) emptyEnv f
  | .rawActionForm f =>
      ∃ (c' : m.Core) (cnt' : m.CountMap),
        evalForm m.ops (m.stateOf c cnt) (m.stateOf c' cnt') emptyEnv f

theorem evalFairRawEnabled_rename (p : GroupPerm sizes) (k : Fin m.fairCount)
    (c : m.Core) (cnt : m.CountMap) :
    m.evalFairRawEnabled k (m.renameCore p c) (m.renameCountMap p cnt) ↔
      m.evalFairRawEnabled k c cnt := by
  unfold evalFairRawEnabled
  cases hk : m.fairEnabledIr k with
  | graphStep => exact Iff.rfl
  | stateForm f =>
    rw [m.stateOf_rename p c cnt, ← renameEnv_empty p]
    exact evalForm_equivariant p m.ops _ _ _ f
  | rawActionForm f =>
    rw [m.stateOf_rename p c cnt]
    constructor
    · rintro ⟨c', cnt', h⟩
      refine ⟨m.renameCore p.inverse c', m.renameCountMap p.inverse cnt', ?_⟩
      have hc' := m.stateOf_rename p (m.renameCore p.inverse c') (m.renameCountMap p.inverse cnt')
      rw [m.renameCore_right p c', m.renameCountMap_right p cnt'] at hc'
      rw [hc', ← renameEnv_empty p] at h
      exact (evalForm_equivariant p m.ops _ _ _ f).mp h
    · rintro ⟨c', cnt', h⟩
      refine ⟨m.renameCore p c', m.renameCountMap p cnt', ?_⟩
      rw [m.stateOf_rename p c' cnt', ← renameEnv_empty p]
      exact (evalForm_equivariant p m.ops _ _ _ f).mpr h

/-! ### Stage 1: Instantiated `MessageCountRule.Model` -/

def msgModel : MessageCountRule.Model m.Core m.Idx m.Tag m.Elem m.Witness InitCount StepCount where
  univ := m.elemUniv
  univ_nodup := m.elemUniv_nodup
  univ_complete := m.elemUniv_complete
  tagOf := Prod.fst
  pool := m.pool
  initBuf := m.initBuf
  initGuard := fun ib c w =>
    evalBounds m.ops (m.stateOf c m.zeroCount) (m.stateOf c m.zeroCount) emptyEnv (m.initBounds ib) w.1 ∧
    evalForm m.ops (m.stateOf c m.zeroCount) (m.stateOf c m.zeroCount) (pushList emptyEnv w.1) (m.initGuard ib)
  stepBuf := m.stepBuf
  poolMono := m.poolMono
  stepValid := m.stepValid
  stepGuard := fun sb c c' cnt cnt' w =>
    evalBounds m.ops (m.stateOf c cnt) (m.stateOf c' cnt') emptyEnv (m.stepBounds sb) w.1 ∧
    evalForm m.ops (m.stateOf c cnt) (m.stateOf c' cnt') (pushList emptyEnv w.1) (m.stepGuard sb) ∧
    (m.stepUsesIdx sb = true →
      evalExpr m.ops (m.stateOf c cnt) (m.stateOf c' cnt') (pushList emptyEnv w.1) (m.stepIdxExpr sb) =
        symDomElemToVal m.ops m.idxSpec w.2.1) ∧
    evalForm m.ops (m.stateOf c cnt) (m.stateOf c' cnt')
      (pushList (pushList emptyEnv w.1) (domTupleToVals m.ops m.tagSpecs w.2.2))
      (m.stepTagFilter sb)
  stepIdx := fun _ _ w => w.2.1
  stepTag := fun _ _ w => w.2.2
  stepSubsetMask := m.stepSubsetMask
  observe := fun c cnt => evalForm m.ops (m.stateOf c cnt) (m.stateOf c cnt) emptyEnv m.obsForm
  initObserve := fun c cnt => evalForm m.ops (m.stateOf c cnt) (m.stateOf c cnt) emptyEnv m.initObsForm
  constraint := fun c cnt => evalForm m.ops (m.stateOf c cnt) (m.stateOf c cnt) emptyEnv m.constraintForm
  actionConstraint := fun c c' cnt cnt' =>
    evalForm m.ops (m.stateOf c cnt) (m.stateOf c' cnt') emptyEnv m.actionConstraintForm
  actionObserve := fun c c' cnt cnt' =>
    evalForm m.ops (m.stateOf c cnt) (m.stateOf c' cnt') emptyEnv m.actionObsForm
  stateAtomCount := m.stateAtomCount
  actionAtomCount := m.actionAtomCount
  fairCount := m.fairCount
  stateAtom := m.evalStateAtom
  actionAtomAction := fun j c c' cnt cnt' =>
    evalForm m.ops (m.stateOf c cnt) (m.stateOf c' cnt') emptyEnv (m.actionAtomSpec j).effectiveAction
  actionAtomCoreSub := fun j c c' cnt cnt' =>
    evalForm m.ops (m.stateOf c cnt) (m.stateOf c' cnt') emptyEnv (m.actionAtomSpec j).coreSubForm
  actionAtomSubBuf := fun j => (m.actionAtomSpec j).bufSub.toBufSubKind
  actionAtomBufEqOk := fun j sb hact => by
    rw [SymBufSub.toBufSubKind_isActive] at hact
    exact m.actionAtomBufEqOk j sb hact
  fairStrong := m.fairStrong
  fairEnabledIsGraph := fun k => (m.fairEnabledIr k).isGraph
  fairAction := fun k c c' cnt cnt' =>
    evalForm m.ops (m.stateOf c cnt) (m.stateOf c' cnt') emptyEnv (m.fairSpec k).effectiveAction
  fairCoreSub := fun k c c' cnt cnt' =>
    evalForm m.ops (m.stateOf c cnt) (m.stateOf c' cnt') emptyEnv (m.fairSpec k).coreSubForm
  fairSubBuf := fun k => (m.fairSpec k).bufSub.toBufSubKind
  fairRawEnabled := m.evalFairRawEnabled
  fairBufEqOk := fun k sb hact => by
    rw [SymBufSub.toBufSubKind_isActive] at hact
    exact m.fairBufEqOk k sb hact

abbrev CState := m.msgModel.CState
abbrev RState := m.msgModel.RState

def concrete : System m.CState := m.msgModel.concrete
def intermediate : System m.RState := m.msgModel.reduced
def constrainedConcrete : ConstrainedSystem m.CState := m.msgModel.constrainedConcrete
def constrainedIntermediate : ConstrainedSystem m.RState := m.msgModel.constrainedReduced
def msgCountProject (s : m.CState) : m.RState := m.msgModel.project s
def msgCountReachProject (s : {x // Reachable m.concrete x}) : {y // Reachable m.intermediate y} :=
  m.msgModel.reachProject s

theorem msg_count_certificate :
    Certificate (reachableSystem m.concrete) (reachableSystem m.intermediate) m.msgCountReachProject :=
  m.msgModel.certificate

theorem msg_count_constrained_certificate :
    ConstrainedCertificate
      (reachableConstrainedSystem m.constrainedConcrete)
      (reachableConstrainedSystem m.constrainedIntermediate)
      m.msgCountReachProject :=
  m.msgModel.constrained_certificate

/-! ### Stage 2: Equivariance of Reduced System, Action Specs, and `OrbitQuotient` -/

def renameRState (p : GroupPerm sizes) (a : m.RState) : m.RState :=
  (m.renameCore p a.1, m.renameCountMap p a.2)

theorem renameRState_identity (a : m.RState) : m.renameRState GroupPerm.identity a = a :=
  Prod.ext (m.renameCore_identity a.1) (m.renameCountMap_identity a.2)

theorem renameRState_then (p q : GroupPerm sizes) (a : m.RState) :
    m.renameRState (p.then q) a = m.renameRState q (m.renameRState p a) :=
  Prod.ext (m.renameCore_then p q a.1) (m.renameCountMap_then p q a.2)

theorem renameRState_inverse (p : GroupPerm sizes) (a : m.RState) :
    m.renameRState p.inverse (m.renameRState p a) = a :=
  Prod.ext (m.renameCore_inverse p a.1) (m.renameCountMap_inverse p a.2)

theorem poolCounts_rename (p : GroupPerm sizes) (c : m.Core) (k : m.Tag) :
    m.msgModel.poolCounts (m.renameCore p c) (m.renameTag p k) = m.msgModel.poolCounts c k := by
  unfold MessageCountRule.Model.poolCounts
  have hpool : m.pool (m.renameCore p c) = fun x => m.pool c (m.renameElem p.inverse x) := by
    funext x
    have h1 := m.pool_rename p c (m.renameElem p.inverse x)
    have hr : m.renameElem p (m.renameElem p.inverse x) = x :=
      Prod.ext (renameDomTuple_right p x.1) (renameDomTuple_right p x.2)
    rwa [hr] at h1
  change bucketCount m.elemUniv Prod.fst (m.pool (m.renameCore p c)) (m.renameTag p k) =
    bucketCount m.elemUniv Prod.fst (m.pool c) k
  rw [hpool]
  exact bucketCount_bijective_eq m.elemUniv Prod.fst m.elemUniv_nodup m.elemUniv_complete
    (m.renameElem p) (m.renameElem p.inverse)
    (fun x => Prod.ext (renameDomTuple_inverse p x.1) (renameDomTuple_inverse p x.2))
    (fun x => Prod.ext (renameDomTuple_right p x.1) (renameDomTuple_right p x.2))
    (m.renameTag p) (m.renameTag p.inverse)
    (renameDomTuple_inverse p) (fun _ => rfl) (m.pool c) k

theorem poolCounts_rename_fn (p : GroupPerm sizes) (c : m.Core) :
    m.msgModel.poolCounts (m.renameCore p c) =
      fun t => m.msgModel.poolCounts c (m.renameTag p.inverse t) := by
  funext t
  have h := m.poolCounts_rename p c (m.renameTag p.inverse t)
  rwa [show m.renameTag p (m.renameTag p.inverse t) = t from renameDomTuple_right p t] at h

theorem subset_pool_rename (p : GroupPerm sizes) (c c' : m.Core) :
    subset (m.pool (m.renameCore p c)) (m.pool (m.renameCore p c')) ↔
      subset (m.pool c) (m.pool c') := by
  constructor
  · intro h e he
    have h1 := h (m.renameElem p e) ((m.pool_rename p c e).symm ▸ he)
    rwa [m.pool_rename p c' e] at h1
  · intro h e he
    have hr : m.renameElem p (m.renameElem p.inverse e) = e :=
      Prod.ext (renameDomTuple_right p e.1) (renameDomTuple_right p e.2)
    have h1 := m.pool_rename p c (m.renameElem p.inverse e)
    have h2 := m.pool_rename p c' (m.renameElem p.inverse e)
    rw [hr] at h1 h2
    rw [h2]
    exact h (m.renameElem p.inverse e) (h1 ▸ he)

private theorem initGuard_rename (p : GroupPerm sizes) (ib : Fin InitCount) (c : m.Core) (w : m.Witness) :
    m.msgModel.initGuard ib (m.renameCore p c) (m.renameW p w) ↔ m.msgModel.initGuard ib c w := by
  simp only [msgModel, renameW]
  rw [m.stateOf_rename_zero p c, ← renameEnv_empty p]
  refine and_congr (evalBounds_equivariant p m.ops _ _ emptyEnv (m.initBounds ib) w.1) ?_
  rw [← renameEnv_pushList p emptyEnv w.1]
  exact evalForm_equivariant p m.ops _ _ _ (m.initGuard ib)

private theorem stepGuard_rename (p : GroupPerm sizes) (sb : Fin StepCount)
    (c c' : m.Core) (cnt cnt' : m.CountMap) (w : m.Witness) :
    m.msgModel.stepGuard sb (m.renameCore p c) (m.renameCore p c')
        (m.renameCountMap p cnt) (m.renameCountMap p cnt') (m.renameW p w) ↔
      m.msgModel.stepGuard sb c c' cnt cnt' w := by
  simp only [msgModel, renameW, renameIdx, renameTag]
  rw [m.stateOf_rename p c cnt, m.stateOf_rename p c' cnt']
  have h1 := evalBounds_equivariant p m.ops (m.stateOf c cnt) (m.stateOf c' cnt') emptyEnv (m.stepBounds sb) w.1
  rw [renameEnv_empty p] at h1
  have h2 := evalForm_equivariant p m.ops (m.stateOf c cnt) (m.stateOf c' cnt') (pushList emptyEnv w.1) (m.stepGuard sb)
  rw [renameEnv_pushList, renameEnv_empty] at h2
  have h3 := evalExpr_equivariant p m.ops (m.stateOf c cnt) (m.stateOf c' cnt') (pushList emptyEnv w.1) (m.stepIdxExpr sb)
  rw [renameEnv_pushList, renameEnv_empty] at h3
  have h4 := evalForm_equivariant p m.ops (m.stateOf c cnt) (m.stateOf c' cnt')
    (pushList (pushList emptyEnv w.1) (domTupleToVals m.ops m.tagSpecs w.2.2)) (m.stepTagFilter sb)
  rw [renameEnv_pushList, renameEnv_pushList, renameEnv_empty] at h4
  refine and_congr h1 (and_congr h2 (and_congr ?_ ?_))
  · apply imp_congr Iff.rfl
    rw [h3, ← symDomElemToVal_rename m.ops m.idxSpec p w.2.1]
    exact renameVal_injective p
  · rw [domTupleToVals_rename m.ops p m.tagSpecs w.2.2]
    exact h4

theorem reduced_initial_rename (p : GroupPerm sizes) (a : m.RState) :
    m.intermediate.initial (m.renameRState p a) ↔ m.intermediate.initial a := by
  have hfwd : ∀ (q : GroupPerm sizes) (x : m.RState),
      m.intermediate.initial x → m.intermediate.initial (m.renameRState q x) := by
    intro q x ⟨ib, w, hg, hbuf⟩
    refine ⟨ib, m.renameW q w, (m.initGuard_rename q ib x.1 w).mpr hg, ?_⟩
    change initBufReducedRel (m.initBuf ib) (m.msgModel.poolCounts (m.renameCore q x.1)) (m.renameCountMap q x.2)
    rw [m.poolCounts_rename_fn q x.1]
    exact (initBufReducedRel_rename (m.initBuf ib)
      (m.renameIdx q) (m.renameIdx q.inverse) (renameSymDomElem_inverse q)
      (m.renameTag q) (m.renameTag q.inverse) (renameDomTuple_inverse q)
      (m.msgModel.poolCounts x.1) x.2).mpr hbuf
  constructor
  · intro h
    have h1 := hfwd p.inverse (m.renameRState p a) h
    rwa [m.renameRState_inverse p a] at h1
  · exact hfwd p a

theorem reduced_next_rename (p : GroupPerm sizes) (a b : m.RState)
    (h : m.intermediate.next a b) :
    m.intermediate.next (m.renameRState p a) (m.renameRState p b) := by
  rcases h with ⟨sb, w, hg, hmono, hbuf⟩
  refine ⟨sb, m.renameW p w, (m.stepGuard_rename p sb a.1 b.1 a.2 b.2 w).mpr hg, ?_, ?_⟩
  · intro hm
    exact (m.subset_pool_rename p a.1 b.1).mpr (hmono hm)
  · change stepBufReducedRel (m.stepBuf sb)
      (m.msgModel.poolCounts (m.renameCore p a.1)) (m.msgModel.poolCounts (m.renameCore p b.1))
      (m.renameIdx p w.2.1) (m.renameTag p w.2.2)
      (m.stepSubsetMask sb (m.renameCore p a.1) (m.renameW p w))
      (m.renameCountMap p a.2) (m.renameCountMap p b.2)
    have hmask : m.stepSubsetMask sb (m.renameCore p a.1) (m.renameW p w) =
        fun t => m.stepSubsetMask sb a.1 w (m.renameTag p.inverse t) := by
      funext t
      have h1 := m.stepSubsetMask_rename p sb a.1 w (m.renameTag p.inverse t)
      rwa [show m.renameTag p (m.renameTag p.inverse t) = t from renameDomTuple_right p t] at h1
    rw [m.poolCounts_rename_fn p a.1, m.poolCounts_rename_fn p b.1, hmask]
    exact (stepBufReducedRel_rename (m.stepBuf sb)
      (m.renameIdx p) (m.renameIdx p.inverse) (renameSymDomElem_inverse p) (renameSymDomElem_right p)
      (m.renameTag p) (m.renameTag p.inverse) (renameDomTuple_inverse p) (renameDomTuple_right p)
      (m.msgModel.poolCounts a.1) (m.msgModel.poolCounts b.1)
      w.2.1 w.2.2 (m.stepSubsetMask sb a.1 w) a.2 b.2).mpr hbuf

theorem symBufSubChanged_rename (p : GroupPerm sizes) (sub : SymBufSub m.idxSpec)
    (pre post : m.CountMap) :
    bufSubChangedReduced sub.toBufSubKind (m.renameCountMap p pre) (m.renameCountMap p post) ↔
      bufSubChangedReduced sub.toBufSubKind pre post := by
  cases sub with
  | none => exact Iff.rfl
  | whole =>
    simp only [SymBufSub.toBufSubKind, bufSubChangedReduced]
    exact not_congr ⟨m.renameCountMap_inj p, congrArg (m.renameCountMap p)⟩
  | fixedIndices ixs =>
    simp only [SymBufSub.toBufSubKind, bufSubChangedReduced, List.mem_map]
    have hcoord : ∀ fi : Fin m.idxSpec.fixedCount,
        (m.renameCountMap p post (.fixed fi) = m.renameCountMap p pre (.fixed fi)) ↔
        (post (.fixed fi) = pre (.fixed fi)) := by
      intro fi
      change (fun t => post (.fixed fi) (renameDomTuple p.inverse t)) =
             (fun t => pre (.fixed fi) (renameDomTuple p.inverse t)) ↔
             post (.fixed fi) = pre (.fixed fi)
      exact fn_rename_eq_iff (renameDomTuple p) (renameDomTuple p.inverse)
        (renameDomTuple_inverse p) _ _
    constructor
    · rintro ⟨_, ⟨fi, hfi, rfl⟩, hne⟩
      exact ⟨.fixed fi, ⟨fi, hfi, rfl⟩, fun h => hne ((hcoord fi).mpr h)⟩
    · rintro ⟨_, ⟨fi, hfi, rfl⟩, hne⟩
      exact ⟨.fixed fi, ⟨fi, hfi, rfl⟩, fun h => hne ((hcoord fi).mp h)⟩

/-- Unified evaluation of `SymActionSpec` shared across both temporal action
atoms and `WF`/`SF` fairness obligations. -/
def evalSymActionSpec (spec : SymActionSpec d VarId m.idxSpec) (a b : m.RState) : Prop :=
  match spec with
  | .form act =>
      evalForm m.ops (m.stateOf a.1 a.2) (m.stateOf b.1 b.2) emptyEnv act
  | .angle act coreSub bufSub =>
      evalForm m.ops (m.stateOf a.1 a.2) (m.stateOf b.1 b.2) emptyEnv act ∧
      (evalForm m.ops (m.stateOf a.1 a.2) (m.stateOf b.1 b.2) emptyEnv coreSub ∨
       bufSubChangedReduced bufSub.toBufSubKind a.2 b.2)

theorem evalSymActionSpec_rename (p : GroupPerm sizes) (spec : SymActionSpec d VarId m.idxSpec)
    (a b : m.RState) :
    m.evalSymActionSpec spec (m.renameRState p a) (m.renameRState p b) ↔
      m.evalSymActionSpec spec a b := by
  cases spec with
  | form act =>
    simp only [evalSymActionSpec, renameRState]
    rw [m.stateOf_rename p a.1 a.2, m.stateOf_rename p b.1 b.2, ← renameEnv_empty p]
    exact evalForm_equivariant p m.ops _ _ _ act
  | angle act coreSub bufSub =>
    simp only [evalSymActionSpec, renameRState]
    rw [m.stateOf_rename p a.1 a.2, m.stateOf_rename p b.1 b.2, ← renameEnv_empty p]
    exact and_congr (evalForm_equivariant p m.ops _ _ _ act)
      (or_congr (evalForm_equivariant p m.ops _ _ _ coreSub) (m.symBufSubChanged_rename p bufSub a.2 b.2))

private theorem evalSymActionSpec_iff_msgReduced (spec : SymActionSpec d VarId m.idxSpec)
    (a b : m.RState) :
    (if (spec.bufSub.toBufSubKind (sizes := sizes)).isActive then
       evalForm m.ops (m.stateOf a.1 a.2) (m.stateOf b.1 b.2) emptyEnv spec.effectiveAction ∧
       (evalForm m.ops (m.stateOf a.1 a.2) (m.stateOf b.1 b.2) emptyEnv spec.coreSubForm ∨
        bufSubChangedReduced (spec.bufSub.toBufSubKind (sizes := sizes)) a.2 b.2)
     else
       evalForm m.ops (m.stateOf a.1 a.2) (m.stateOf b.1 b.2) emptyEnv spec.effectiveAction) ↔
    m.evalSymActionSpec spec a b := by
  rw [SymBufSub.toBufSubKind_isActive]
  cases spec with
  | form act =>
    simp only [SymActionSpec.bufSub, SymBufSub.isActive, SymActionSpec.effectiveAction,
      Bool.false_eq_true, ↓reduceIte, evalSymActionSpec]
  | angle act coreSub bufSub =>
    cases bufSub with
    | none =>
      simp only [SymActionSpec.bufSub, SymBufSub.isActive, SymActionSpec.effectiveAction,
        SymBufSub.toBufSubKind, bufSubChangedReduced, Bool.false_eq_true, ↓reduceIte,
        evalSymActionSpec, evalForm, evalFormRec, or_false]
    | whole =>
      simp only [SymActionSpec.bufSub, SymBufSub.isActive, SymActionSpec.effectiveAction,
        SymActionSpec.coreSubForm, ↓reduceIte, evalSymActionSpec]
    | fixedIndices ixs =>
      cases ixs with
      | nil =>
        simp only [SymActionSpec.bufSub, SymBufSub.isActive, SymActionSpec.effectiveAction,
          SymBufSub.toBufSubKind, List.map_nil, bufSubChangedReduced, List.not_mem_nil,
          false_and, exists_false, Bool.false_eq_true, ↓reduceIte, evalSymActionSpec,
          evalForm, evalFormRec, or_false]
      | cons x xs =>
        simp only [SymActionSpec.bufSub, SymBufSub.isActive, SymActionSpec.effectiveAction,
          SymActionSpec.coreSubForm, ↓reduceIte, evalSymActionSpec]

def orbitQuotient : OrbitQuotient sizes m.RState where
  system := m.constrainedIntermediate
  rename := m.renameRState
  rename_identity := m.renameRState_identity
  rename_then := m.renameRState_then
  rename_inverse := m.renameRState_inverse
  next_rename := fun p _ a b h => m.reduced_next_rename p a b h
  safe_rename := fun p _ a => by
    change evalForm m.ops (m.stateOf (m.renameCore p a.1) (m.renameCountMap p a.2))
        (m.stateOf (m.renameCore p a.1) (m.renameCountMap p a.2)) emptyEnv m.obsForm ↔ _
    rw [m.stateOf_rename p a.1 a.2, ← renameEnv_empty p]
    exact evalForm_equivariant p m.ops _ _ _ m.obsForm
  initSafe_rename := fun p _ a => by
    change evalForm m.ops (m.stateOf (m.renameCore p a.1) (m.renameCountMap p a.2))
        (m.stateOf (m.renameCore p a.1) (m.renameCountMap p a.2)) emptyEnv m.initObsForm ↔ _
    rw [m.stateOf_rename p a.1 a.2, ← renameEnv_empty p]
    exact evalForm_equivariant p m.ops _ _ _ m.initObsForm
  constraint_rename := fun p _ a => by
    change evalForm m.ops (m.stateOf (m.renameCore p a.1) (m.renameCountMap p a.2))
        (m.stateOf (m.renameCore p a.1) (m.renameCountMap p a.2)) emptyEnv m.constraintForm ↔ _
    rw [m.stateOf_rename p a.1 a.2, ← renameEnv_empty p]
    exact evalForm_equivariant p m.ops _ _ _ m.constraintForm
  actionConstraint_rename := fun p _ a b => by
    change evalForm m.ops (m.stateOf (m.renameCore p a.1) (m.renameCountMap p a.2))
        (m.stateOf (m.renameCore p b.1) (m.renameCountMap p b.2)) emptyEnv m.actionConstraintForm ↔ _
    rw [m.stateOf_rename p a.1 a.2, m.stateOf_rename p b.1 b.2, ← renameEnv_empty p]
    exact evalForm_equivariant p m.ops _ _ _ m.actionConstraintForm
  actionSafe_rename := fun p _ a b => by
    change evalForm m.ops (m.stateOf (m.renameCore p a.1) (m.renameCountMap p a.2))
        (m.stateOf (m.renameCore p b.1) (m.renameCountMap p b.2)) emptyEnv m.actionObsForm ↔ _
    rw [m.stateOf_rename p a.1 a.2, m.stateOf_rename p b.1 b.2, ← renameEnv_empty p]
    exact evalForm_equivariant p m.ops _ _ _ m.actionObsForm

abbrev QState := Quotient m.orbitQuotient.setoid

def Orbit (a b : m.RState) : Prop :=
  m.orbitQuotient.Orbit a b

def symProject (a : m.RState) : m.QState :=
  m.orbitQuotient.symProject a

def reduced : System m.QState :=
  m.orbitQuotient.reduced

def constrainedReduced : ConstrainedSystem m.QState :=
  m.orbitQuotient.constrainedReduced

theorem symmetry_certificate :
    Certificate m.intermediate m.reduced m.symProject :=
  m.orbitQuotient.symmetry_certificate

theorem symmetry_constrained_certificate :
    ConstrainedCertificate m.constrainedIntermediate m.constrainedReduced m.symProject :=
  m.orbitQuotient.symmetry_constrained_certificate

def project (s : m.CState) : m.QState :=
  m.orbitQuotient.composeProject m.msgCountProject s

def reachProject (s : {x // Reachable m.concrete x}) : {q // Reachable m.reduced q} :=
  liftProject m.symmetry_certificate (m.msgCountReachProject s)

theorem certificate :
    Certificate (reachableSystem m.concrete) (reachableSystem m.reduced) m.reachProject :=
  compose (p := m.msgCountReachProject) (q := liftProject m.symmetry_certificate)
    m.msg_count_certificate (liftReachableCertificate m.symmetry_certificate)

theorem optimization_correct :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ q, Reachable m.reduced q → m.reduced.safe q) := by
  rw [reachableSystem_safety m.concrete, reachableSystem_safety m.reduced]
  exact safety_iff m.certificate

theorem specification_correct :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ q, Reachable (withStuttering m.reduced) q → m.reduced.safe q) := by
  simpa only [stuttering_reachable_iff] using m.optimization_correct

theorem counterexample_lifts {q} (hq : Reachable m.reduced q) (bad : ¬ m.reduced.safe q) :
    ∃ s, Reachable m.concrete s ∧ m.project s = q ∧ ¬ m.concrete.safe s := by
  obtain ⟨s, _, he⟩ := reachable_backward m.certificate (reachableSystem_all m.reduced ⟨q, hq⟩)
  have hval : m.project s.val = q := congrArg Subtype.val he
  refine ⟨s.val, s.property, hval, ?_⟩
  intro good
  apply bad
  rw [← hval]
  exact (m.certificate.observe s).mp good

theorem deadlock_preserved (s : {x // Reachable m.concrete x}) :
    (¬ ∃ t, m.concrete.next s.val t) ↔ (¬ ∃ q, m.reduced.next (m.project s.val) q) := by
  have h1 := certificate_deadlock_preserved m.certificate s
  constructor
  · intro hno ⟨q, hq⟩
    have hq' : (reachableSystem m.reduced).next (m.reachProject s) ⟨q, .step (m.reachProject s).property hq⟩ := hq
    exact h1.mp (fun ⟨t, ht⟩ => hno ⟨t.val, ht⟩) ⟨_, hq'⟩
  · intro hno ⟨t, ht⟩
    have ht' : (reachableSystem m.concrete).next s ⟨t, .step s.property ht⟩ := ht
    exact h1.mpr (fun ⟨q, hq⟩ => hno ⟨q.val, hq⟩) ⟨_, ht'⟩

theorem orbit_key_equivalent (s t : m.CState) :
    m.project s = m.project t ↔ m.Orbit (m.msgCountProject s) (m.msgCountProject t) :=
  m.orbitQuotient.compose_orbit_key_equivalent m.msgCountProject s t

/-! ### Constrained Safety Theorems -/

theorem constrained_certificate :
    ConstrainedCertificate
      (reachableConstrainedSystem m.constrainedConcrete)
      (reachableConstrainedSystem m.constrainedReduced)
      m.reachProject :=
  composeConstrained (p := m.msgCountReachProject) (q := liftProject m.symmetry_certificate)
    m.msg_count_constrained_certificate
    (liftReachableConstrainedCertificate m.symmetry_constrained_certificate)

theorem constrained_optimization_correct :
    ConstrainedSafe m.constrainedConcrete ↔ ConstrainedSafe m.constrainedReduced :=
  reachableConstrained_optimization_correct m.constrained_certificate

theorem constrained_init_counterexample_lifts {q}
    (hq : m.constrainedReduced.initial q)
    (bad : ¬ (m.constrainedReduced.safe q ∧ m.constrainedReduced.initSafe q)) :
    ∃ s, m.constrainedConcrete.initial s ∧ m.project s = q ∧
      ¬ (m.constrainedConcrete.safe s ∧ m.constrainedConcrete.initSafe s) :=
  reachableConstrained_init_counterexample_lifts m.constrained_certificate (fun _ => rfl) hq bad

theorem constrained_step_counterexample_lifts {q r}
    (hq : AdmittedReachable m.constrainedReduced q) (hqr : m.constrainedReduced.next q r)
    (bad : ¬ (m.constrainedReduced.safe r ∧ m.constrainedReduced.actionSafe q r)) :
    ∃ s t, AdmittedReachable m.constrainedConcrete s ∧ m.constrainedConcrete.next s t ∧
      m.project s = q ∧ m.project t = r ∧
      ¬ (m.constrainedConcrete.safe t ∧ m.constrainedConcrete.actionSafe s t) :=
  reachableConstrained_step_counterexample_lifts m.constrained_certificate (fun _ => rfl) hq hqr bad

theorem admitted_deadlock_preserved :
    (∃ s, AdmittedReachable m.constrainedConcrete s ∧ ¬ ∃ t, m.constrainedConcrete.next s t) ↔
    (∃ q, AdmittedReachable m.constrainedReduced q ∧ ¬ ∃ r, m.constrainedReduced.next q r) :=
  reachableConstrained_admitted_deadlock_preserved m.constrained_certificate

/-! ### Stage 2 Temporal Composition via `TemporalSymBridge` -/

def temporalSystem : TemporalSystem sizes m.RState where
  oq := m.orbitQuotient
  numStateAtoms := m.stateAtomCount
  numActionAtoms := m.actionAtomCount
  numFair := m.fairCount
  stateAtom := fun i a => m.evalStateAtom i a.1 a.2
  actionAtom := fun j a b => m.evalSymActionSpec (m.actionAtomSpec j) a b
  fairTaken := fun k a b => m.evalSymActionSpec (m.fairSpec k) a b
  fairStrong := m.fairStrong
  fairEnabledSpec := fun k =>
    if (m.fairEnabledIr k).isGraph then .graphStep
    else .statePred (fun a => m.evalFairRawEnabled k a.1 a.2)
  stateAtom_rename := fun p _ i a => m.evalStateAtom_rename p i a.1 a.2
  actionAtom_rename := fun p _ j a b => m.evalSymActionSpec_rename p (m.actionAtomSpec j) a b
  fairTaken_rename := fun p _ k a b => m.evalSymActionSpec_rename p (m.fairSpec k) a b
  fairEnabledSpec_rename := fun p _ k => by
    cases hg : (m.fairEnabledIr k).isGraph
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro a
      exact m.evalFairRawEnabled_rename p k a.1 a.2
    · simp only [↓reduceIte]

def temporalBridge : TemporalSymBridge (S := m.CState) m.temporalSystem where
  tp := m.msgModel.toTemporalProjection
  initial_iff _ := Iff.rfl
  next_iff _ _ := Iff.rfl
  constraint_iff _ := Iff.rfl
  actionConstraint_iff _ _ := Iff.rfl
  stateAtom_iff _ _ := Iff.rfl
  actionAtom_iff j a b := m.evalSymActionSpec_iff_msgReduced (m.actionAtomSpec j) a b
  fairStrong_eq _ := rfl
  fairTaken_iff k a b := m.evalSymActionSpec_iff_msgReduced (m.fairSpec k) a b
  fairEnabled_iff k a := by
    unfold TemporalProjection.reducedFairEnabled TemporalSystem.fairEnabled
    have h1 : m.msgModel.toTemporalProjection.fairEnabledIsGraph k = (m.fairEnabledIr k).isGraph := rfl
    have h2 : m.temporalSystem.fairEnabledSpec k =
        if (m.fairEnabledIr k).isGraph then .graphStep
        else .statePred (fun x => m.evalFairRawEnabled k x.1 x.2) := rfl
    rw [h1, h2]
    by_cases hg : (m.fairEnabledIr k).isGraph = true
    · simp only [hg, ↓reduceIte]
      constructor
      · rintro ⟨b, hstep, htk⟩
        exact ⟨b, hstep.elim Or.inl (fun h => Or.inr h.symm),
          (m.evalSymActionSpec_iff_msgReduced (m.fairSpec k) a b).mp htk⟩
      · rintro ⟨b, hstep, htk⟩
        exact ⟨b, hstep.elim Or.inl (fun h => Or.inr h.symm),
          (m.evalSymActionSpec_iff_msgReduced (m.fairSpec k) a b).mpr htk⟩
    · simp only [hg]
      exact Iff.rfl

abbrev ConcreteFairTrace (σ : Nat → m.CState) : Prop :=
  m.msgModel.ConcreteFairTrace σ

abbrev QuotientFairTrace (τ : Nat → m.QState)
    (lbl : Nat → StepLabel m.actionAtomCount m.fairCount) : Prop :=
  m.temporalSystem.QuotientFairTrace τ lbl

abbrev evalConcreteLtl (φ : LtlFormula m.stateAtomCount m.actionAtomCount)
    (σ : Nat → m.CState) (n : Nat) : Prop :=
  m.msgModel.evalConcreteLtl φ σ n

abbrev evalQuotientLtl (φ : LtlFormula m.stateAtomCount m.actionAtomCount)
    (τ : Nat → m.QState) (lbl : Nat → StepLabel m.actionAtomCount m.fairCount) (n : Nat) : Prop :=
  m.temporalSystem.evalQuotientLtl φ τ lbl n

theorem trace_projects (σ : Nat → m.CState) (hσ : m.ConcreteFairTrace σ) :
    let τ : Nat → m.QState := fun n => m.project (σ n)
    let lbl : Nat → StepLabel m.actionAtomCount m.fairCount :=
      fun n => m.temporalSystem.concreteLabel (m.msgCountProject (σ n)) (m.msgCountProject (σ (n + 1)))
    m.QuotientFairTrace τ lbl ∧
      ∀ φ n, m.evalConcreteLtl φ σ n ↔ m.evalQuotientLtl φ τ lbl n :=
  m.temporalBridge.trace_projects σ hσ

theorem quotient_trace_lifts (τ : Nat → m.QState)
    (lbl : Nat → StepLabel m.actionAtomCount m.fairCount)
    (hτ : m.QuotientFairTrace τ lbl) :
    ∃ σ : Nat → m.CState,
      m.ConcreteFairTrace σ ∧
      (∀ n, m.project (σ n) = τ n) ∧
      (∀ n, m.temporalSystem.stepMatchesLabel (m.msgCountProject (σ n)) (m.msgCountProject (σ (n + 1))) (lbl n)) ∧
      (∀ φ n, m.evalConcreteLtl φ σ n ↔ m.evalQuotientLtl φ τ lbl n) :=
  m.temporalBridge.quotient_trace_lifts τ lbl hτ

theorem temporal_optimization_correct (φ : LtlFormula m.stateAtomCount m.actionAtomCount) :
    (∀ σ, m.ConcreteFairTrace σ → m.evalConcreteLtl φ σ 0) ↔
    (∀ τ lbl, m.QuotientFairTrace τ lbl → m.evalQuotientLtl φ τ lbl 0) :=
  m.temporalBridge.compose_temporal_symmetry φ

theorem orbit_finite (q : m.QState) :
    ∃ orbit_cover : List m.RState, ∀ a', m.symProject a' = q → a' ∈ orbit_cover :=
  m.temporalSystem.orbit_finite q

/-- Constructive two-stage periodic concrete lasso lifting combining Stage-2
finite-orbit pigeonhole (`TemporalSymBridge.compose_quotient_lasso_lifts`) with
Stage-1 2-round periodic concrete lasso lifting (`MessageCountRule.Model.reduced_lasso_lifts`). -/
theorem quotient_lasso_lifts
    (lasso : QuotientLasso m.temporalSystem)
    (hfair : m.QuotientFairTrace lasso.trace lasso.labels) :
    ∃ cl : ConcreteLasso m.CState,
      m.ConcreteFairTrace cl.trace ∧
      (∀ n, m.project (cl.trace n) = lasso.trace n) ∧
      (∀ φ, m.evalConcreteLtl φ cl.trace 0 ↔ m.evalQuotientLtl φ lasso.trace lasso.labels 0) := by
  obtain ⟨cover, hcover⟩ := m.orbit_finite lasso.cycleEntry
  exact m.temporalBridge.compose_quotient_lasso_lifts lasso hfair cover hcover
    (fun rl hrl => by
      obtain ⟨cl, _, _, hfairC, hprojC, hevalC⟩ := m.msgModel.reduced_lasso_lifts rl hrl
      exact ⟨cl, hfairC, hprojC, hevalC⟩)

end Model
end

/-! ### Sort Separation Checker for `SymGroupKind::Int` Composed Models -/

def symDomSort {d : Nat} (groupIsInt : Fin d → Bool) (spec : SymDomSpec d) : SortTy d :=
  let gm := groupMaskSort groupIsInt spec.mask
  if spec.fixedCount == 0 then gm else sortJoin groupIsInt gm .atom

def tagCountSort {d : Nat} (groupIsInt : Fin d → Bool) : List (SymDomSpec d) → SortTy d
  | [] => .anyKeyFree
  | s :: ss => .fn (symDomSort groupIsInt s) (tagCountSort groupIsInt ss)

def bufCountSort {d : Nat} (groupIsInt : Fin d → Bool)
    (idxSpec : SymDomSpec d) (enc : BufEncoding d idxSpec)
    (tagSpecs : List (SymDomSpec d)) : SortTy d :=
  match enc with
  | .scalar _ => tagCountSort groupIsInt tagSpecs
  | .indexed => .fn (symDomSort groupIsInt idxSpec) (tagCountSort groupIsInt tagSpecs)

def checkBoundsEnv {d : Nat} {V : Type}
    (groupIsInt : Fin d → Bool) (atomPos : Nat → Option Nat) (varSort : V → SortTy d) :
    List (SortTy d) → List (SetPred d V) → Option (List (SortTy d))
  | env, [] => some env
  | env, dom :: rest =>
      match checkSetPredSortRec groupIsInt atomPos varSort none env dom with
      | some elem => checkBoundsEnv groupIsInt atomPos varSort (elem :: env) rest
      | none => none

def checkSymActionSpecSort {d : Nat} {V : Type} {idxSpec : SymDomSpec d}
    (groupIsInt : Fin d → Bool) (atomPos : Nat → Option Nat) (varSort : V → SortTy d)
    (spec : SymActionSpec d V idxSpec) : Bool :=
  match spec with
  | .form act => checkFormSort groupIsInt atomPos varSort [] act
  | .angle act coreSub _ =>
      checkFormSort groupIsInt atomPos varSort [] act &&
      checkFormSort groupIsInt atomPos varSort [] coreSub

def checkFairEnabledIrSort {d : Nat} {V : Type}
    (groupIsInt : Fin d → Bool) (atomPos : Nat → Option Nat) (varSort : V → SortTy d) :
    FairEnabledIr d V → Bool
  | .graphStep => true
  | .stateForm f => checkFormSort groupIsInt atomPos varSort [] f
  | .rawActionForm f => checkFormSort groupIsInt atomPos varSort [] f

def checkMessageCountSymModelSorts {d InitCount StepCount StateAtomCount ActionAtomCount FairCount : Nat}
    {V : Type}
    (groupIsInt : Fin d → Bool) (atomPos : Nat → Option Nat) (varSort : V → SortTy d)
    (bufVar : V) (idxSpec : SymDomSpec d) (bufEncoding : BufEncoding d idxSpec)
    (tagSpecs unobsSpecs : List (SymDomSpec d))
    (poolExpr : Expr d V)
    (initBounds : Fin InitCount → List (SetPred d V))
    (initGuard : Fin InitCount → Form d V)
    (stepBounds : Fin StepCount → List (SetPred d V))
    (stepGuard : Fin StepCount → Form d V)
    (stepUsesIdx : Fin StepCount → Bool)
    (stepIdxExpr : Fin StepCount → Expr d V)
    (stepTagFilter : Fin StepCount → Form d V)
    (stepSubsetFilter : Fin StepCount → Form d V)
    (obsForm initObsForm constraintForm actionConstraintForm actionObsForm : Form d V)
    (stateAtoms : Fin StateAtomCount → StateAtomForm d V)
    (actionAtoms : Fin ActionAtomCount → SymActionSpec d V idxSpec)
    (fairSpecs : Fin FairCount → SymActionSpec d V idxSpec)
    (fairEnabledIrs : Fin FairCount → FairEnabledIr d V) : Bool :=
  let idxS := symDomSort groupIsInt idxSpec
  let tagSorts := tagSpecs.map (symDomSort groupIsInt)
  !(idxS.isTop) &&
  tagSorts.all (fun s => !(s.isTop)) &&
  unobsSpecs.all (fun sp => !((symDomSort groupIsInt sp).isTop)) &&
  sortCompatible groupIsInt (varSort bufVar) (bufCountSort groupIsInt idxSpec bufEncoding tagSpecs) &&
  (checkExprSortRec groupIsInt atomPos varSort none [] poolExpr).isSome &&
  (List.finRange InitCount).all (fun ib =>
    match checkBoundsEnv groupIsInt atomPos varSort [] (initBounds ib) with
    | some env => checkFormSort groupIsInt atomPos varSort env (initGuard ib)
    | none => false) &&
  (List.finRange StepCount).all (fun sb =>
    match checkBoundsEnv groupIsInt atomPos varSort [] (stepBounds sb) with
    | some env =>
        let tagEnv := tagSorts.foldl (fun acc s => s :: acc) env
        checkFormSort groupIsInt atomPos varSort env (stepGuard sb) &&
        (!(stepUsesIdx sb) ||
          match checkExprSortRec groupIsInt atomPos varSort none env (stepIdxExpr sb) with
          | some ixS => sortCompatible groupIsInt ixS idxS
          | none => false) &&
        checkFormSort groupIsInt atomPos varSort tagEnv (stepTagFilter sb) &&
        checkFormSort groupIsInt atomPos varSort tagEnv (stepSubsetFilter sb)
    | none => false) &&
  checkFormSort groupIsInt atomPos varSort [] obsForm &&
  checkFormSort groupIsInt atomPos varSort [] initObsForm &&
  checkFormSort groupIsInt atomPos varSort [] constraintForm &&
  checkFormSort groupIsInt atomPos varSort [] actionConstraintForm &&
  checkFormSort groupIsInt atomPos varSort [] actionObsForm &&
  (List.finRange StateAtomCount).all (fun i =>
    checkStateAtomFormSort groupIsInt atomPos varSort (stateAtoms i)) &&
  (List.finRange ActionAtomCount).all (fun j =>
    checkSymActionSpecSort groupIsInt atomPos varSort (actionAtoms j)) &&
  (List.finRange FairCount).all (fun k =>
    checkSymActionSpecSort groupIsInt atomPos varSort (fairSpecs k) &&
    checkFairEnabledIrSort groupIsInt atomPos varSort (fairEnabledIrs k))

end TlxOptimization.MessageCountSymRule

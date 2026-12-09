/- Keyed functional-dependency CHOOSE symmetry rule IR built directly over
`ChooseSymPrelude` and `EquivSymCertificate.lean` (`EquivRule`).

Every pure expression, `KSubset` quorum bound, `Maximum`/`Minimum` `Expr.foldSetAC`
fold, guard, constraint, and observation is represented directly as `EquivRule.Expr` /
`EquivRule.Form` / `EquivRule.SetPred` evaluated on `toEquivState s`, inheriting
equivariance from `EquivRule.evalExpr_equivariant` and `EquivRule.evalForm_equivariant`.

Order-dependent projected `CHOOSE` is modeled explicitly via
`ChooseSymPrelude.chooseMinBy` over an arbitrary un-permuted `valRank` universally
quantified in `Semantics` (zero tie-breaker symmetry assumptions), preserving
empty-witness (`none`) errors identically across orbits. Four decidably checked
inductive invariants (`oneShotGuard`, `msgKeyedUniformVal`, `provMapWitness`,
`derivedTagWitness`) discharge uniform value projection across witnesses before
lifting the quotient back to the unrestricted concrete system via
`ChooseSymPrelude.restrictSystem` and `ChooseSymPrelude.restrictConstrained`. -/
set_option autoImplicit false
namespace TlxOptimization.KeyedChooseEquivRule
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open TlxOptimization EquivRule

/-! ### Section 1: EquivRule.Val helper lemmas -/

theorem Val.key_inj {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {k1 k2 : Key sizes} (h : Val.key (A := A) k1 = Val.key k2) : k1 = k2 := by
  have hq : ValEq (K := Key sizes) (A := A) (.key k1) (.key k2) := Quotient.exact h
  have hd : rawDepth (.key k1 : RawVal (Key sizes) A) < 1 := Nat.zero_lt_one
  exact (ValEq_iff_aux (n := 1) hd).mp hq

theorem Val.isSet_set {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (xs : List (Val sizes A)) : Val.isSet (Val.set xs) := trivial

theorem Val.mem_set_iff {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (x : Val sizes A) (xs : List (Val sizes A)) :
    Val.mem x (Val.set xs) ↔ x ∈ xs := by
  change (∃ y ∈ xs.map valOut, mkVal y = x) ↔ x ∈ xs
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
    rwa [valOut_eq]
  · intro hx
    exact ⟨valOut x, List.mem_map_of_mem hx, valOut_eq x⟩

theorem Val.isSet_cup {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {a b : Val sizes A} (ha : Val.isSet a) (hb : Val.isSet b) : Val.isSet (Val.cup a b) := by
  induction a using Quotient.ind with
  | _ ar =>
    induction b using Quotient.ind with
    | _ br =>
      cases ar with
      | set xs =>
        cases br with
        | set ys => exact Val.isSet_set _
        | _ => exact False.elim hb
      | _ => exact False.elim ha

theorem Val.mem_cup_iff {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {a b : Val sizes A} (ha : Val.isSet a) (hb : Val.isSet b) (x : Val sizes A) :
    Val.mem x (Val.cup a b) ↔ Val.mem x a ∨ Val.mem x b := by
  induction a using Quotient.ind with
  | _ ar =>
    induction b using Quotient.ind with
    | _ br =>
      cases ar with
      | set xs =>
        cases br with
        | set ys =>
          change Val.mem x (Val.set (xs.map mkVal ++ ys.map mkVal)) ↔
            (∃ y ∈ xs, mkVal y = x) ∨ (∃ y ∈ ys, mkVal y = x)
          rw [Val.mem_set_iff, List.mem_append, List.mem_map, List.mem_map]
        | _ => exact False.elim hb
      | _ => exact False.elim ha

theorem Val.mem_cup_left {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {a b : Val sizes A} (ha : Val.isSet a) (hb : Val.isSet b) {x : Val sizes A}
    (hx : Val.mem x a) : Val.mem x (Val.cup a b) :=
  (Val.mem_cup_iff ha hb x).mpr (Or.inl hx)

def setElemList {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (v : Val sizes A) : Option (List (Val sizes A)) :=
  match valOut v with
  | .set rs => some (rs.map mkVal)
  | _ => none

theorem setElemList_eq_none_iff {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (v : Val sizes A) : setElemList v = none ↔ ¬ Val.isSet v := by
  unfold setElemList
  have hvo := valOut_eq v
  cases hr : valOut v with
  | set rs =>
    rw [hr] at hvo
    constructor
    · intro h; cases h
    · intro hns
      exfalso; apply hns
      rw [← hvo]
      exact trivial
  | err =>
    rw [hr] at hvo
    constructor
    · intro _ hs; rw [← hvo] at hs; exact hs
    · intro _; rfl
  | atom _ =>
    rw [hr] at hvo
    constructor
    · intro _ hs; rw [← hvo] at hs; exact hs
    · intro _; rfl
  | key _ =>
    rw [hr] at hvo
    constructor
    · intro _ hs; rw [← hvo] at hs; exact hs
    · intro _; rfl
  | seq _ =>
    rw [hr] at hvo
    constructor
    · intro _ hs; rw [← hvo] at hs; exact hs
    · intro _; rfl
  | fn _ =>
    rw [hr] at hvo
    constructor
    · intro _ hs; rw [← hvo] at hs; exact hs
    · intro _; rfl

theorem mem_setElemList_iff {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {v : Val sizes A} {xs : List (Val sizes A)} (h : setElemList v = some xs) (x : Val sizes A) :
    x ∈ xs ↔ Val.mem x v := by
  unfold setElemList at h
  have hvo := valOut_eq v
  cases hr : valOut v with
  | set rs =>
    rw [hr] at h hvo
    injection h with hxs
    subst hxs
    rw [← hvo]
    change x ∈ rs.map mkVal ↔ ∃ y ∈ rs, mkVal y = x
    exact List.mem_map
  | err => rw [hr] at h; cases h
  | atom _ => rw [hr] at h; cases h
  | key _ => rw [hr] at h; cases h
  | seq _ => rw [hr] at h; cases h
  | fn _ => rw [hr] at h; cases h

-- Order-dependent projected CHOOSE over an arbitrary un-permuted `valRank`.
def chooseKeyedProj {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (valRank : RawVal (Key sizes) A → Nat) (sv : Val sizes A)
    (P : Val sizes A → Prop) (fieldAtom : A) : Option (Val sizes A) :=
  match setElemList sv with
  | none => none
  | some xs =>
    let cands := xs.filter (fun m => @decide (P m) (Classical.propDecidable _))
    match ChooseSymPrelude.chooseMinBy (fun m => valRank (valOut m)) cands with
    | none => none
    | some w => some (Val.apply w (Val.atom fieldAtom))

theorem chooseKeyedProj_equivariant {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (valRank : RawVal (Key sizes) A → Nat)
    (sv : Val sizes A) (P P' : Val sizes A → Prop) (fieldAtom : A)
    (hP : ∀ m, P' (renameVal p m) ↔ P m)
    (hagree : ∀ m1 m2, Val.mem m1 sv → P m1 → Val.mem m2 sv → P m2 →
      Val.apply m1 (Val.atom fieldAtom) = Val.apply m2 (Val.atom fieldAtom)) :
    chooseKeyedProj valRank (renameVal p sv) P' fieldAtom =
      (chooseKeyedProj valRank sv P fieldAtom).map (renameVal p) := by
  classical
  unfold chooseKeyedProj
  cases hs : setElemList sv with
  | none =>
    have hns : ¬ Val.isSet sv := (setElemList_eq_none_iff sv).mp hs
    have hns' : ¬ Val.isSet (renameVal p sv) := fun h => hns ((Val.isSet_rename p sv).mp h)
    rw [(setElemList_eq_none_iff (renameVal p sv)).mpr hns']
    rfl
  | some xs =>
    have his : Val.isSet sv := Classical.byContradiction fun hns => by
      have := (setElemList_eq_none_iff sv).mpr hns
      rw [hs] at this; cases this
    have his' : Val.isSet (renameVal p sv) := (Val.isSet_rename p sv).mpr his
    cases hs' : setElemList (renameVal p sv) with
    | none => exact absurd ((setElemList_eq_none_iff _).mp hs') (fun h => h his')
    | some xs' =>
      dsimp only []
      let cands := xs.filter (fun m => @decide (P m) (Classical.propDecidable _))
      let cands' := xs'.filter (fun m => @decide (P' m) (Classical.propDecidable _))
      change (match ChooseSymPrelude.chooseMinBy (fun m => valRank (valOut m)) cands' with
        | none => none | some w => some (Val.apply w (Val.atom fieldAtom))) =
        (match ChooseSymPrelude.chooseMinBy (fun m => valRank (valOut m)) cands with
        | none => none | some w => some (Val.apply w (Val.atom fieldAtom))).map (renameVal p)
      cases hc : ChooseSymPrelude.chooseMinBy (fun m => valRank (valOut m)) cands with
      | none =>
        have hnil : cands = [] := (ChooseSymPrelude.chooseMinBy_eq_none _ _).mp hc
        have hnil' : cands' = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro w' hw'
          have hmem' := List.mem_filter.mp hw'
          have hv' : Val.mem w' (renameVal p sv) := (mem_setElemList_iff hs' w').mp hmem'.1
          have hp' : P' w' := of_decide_eq_true hmem'.2
          let w0 := renameVal p.inverse w'
          have hv0 : Val.mem w0 sv := by
            have := (Val.mem_rename p w0 sv).mp
            rw [renameVal_right] at this
            exact this hv'
          have hp0 : P w0 := by
            have := (hP w0).mp
            rw [renameVal_right] at this
            exact this hp'
          have hw0_in : w0 ∈ cands := List.mem_filter.mpr
            ⟨(mem_setElemList_iff hs w0).mpr hv0, decide_eq_true hp0⟩
          rw [hnil] at hw0_in
          exact List.not_mem_nil hw0_in
        rw [(ChooseSymPrelude.chooseMinBy_eq_none _ _).mpr hnil']
        rfl
      | some w =>
        have hw_mem := List.mem_filter.mp (ChooseSymPrelude.chooseMinBy_mem _ hc)
        have hvw : Val.mem w sv := (mem_setElemList_iff hs w).mp hw_mem.1
        have hpw : P w := of_decide_eq_true hw_mem.2
        have hne' : cands' ≠ [] := by
          intro hnil'
          have hmem_pw : renameVal p w ∈ cands' := List.mem_filter.mpr
            ⟨(mem_setElemList_iff hs' (renameVal p w)).mpr ((Val.mem_rename p w sv).mpr hvw),
             decide_eq_true ((hP w).mpr hpw)⟩
          rw [hnil'] at hmem_pw
          exact List.not_mem_nil hmem_pw
        cases hc' : ChooseSymPrelude.chooseMinBy (fun m => valRank (valOut m)) cands' with
        | none => exact absurd ((ChooseSymPrelude.chooseMinBy_eq_none _ _).mp hc') hne'
        | some w' =>
          have hw'_mem := List.mem_filter.mp (ChooseSymPrelude.chooseMinBy_mem _ hc')
          have hvw' : Val.mem w' (renameVal p sv) := (mem_setElemList_iff hs' w').mp hw'_mem.1
          have hpw' : P' w' := of_decide_eq_true hw'_mem.2
          let w0 := renameVal p.inverse w'
          have hvw0 : Val.mem w0 sv := by
            have := (Val.mem_rename p w0 sv).mp
            rw [renameVal_right] at this
            exact this hvw'
          have hpw0 : P w0 := by
            have := (hP w0).mp
            rw [renameVal_right] at this
            exact this hpw'
          have hval_eq : Val.apply w0 (Val.atom fieldAtom) = Val.apply w (Val.atom fieldAtom) :=
            hagree w0 w hvw0 hpw0 hvw hpw
          simp only [Option.map_some]
          congr 1
          have hren := Val.apply_rename p w0 (Val.atom fieldAtom)
          rw [renameVal_right, Val.rename_atom] at hren
          rw [hren, hval_eq]

/-! ### Section 2: Record fields & field updates with injective atom table -/

def getField {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (v : Val sizes A) (fid : Nat) : Val sizes A :=
  Val.apply v (Val.atom (ops.atomVal fid))

def getFields {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (v : Val sizes A) (fids : List Nat) : List (Val sizes A) :=
  fids.map (getField ops v)

theorem getField_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (ops : AtomOps A) (v : Val sizes A) (fid : Nat) :
    getField ops (renameVal p v) fid = renameVal p (getField ops v fid) := by
  unfold getField
  have h := Val.apply_rename p v (Val.atom (ops.atomVal fid))
  rwa [Val.rename_atom] at h

theorem getFields_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (ops : AtomOps A) (v : Val sizes A) (fids : List Nat) :
    getFields ops (renameVal p v) fids = (getFields ops v fids).map (renameVal p) := by
  unfold getFields
  rw [List.map_map]
  apply List.map_congr_left
  intro fid _
  exact getField_rename p ops v fid

def hasRecordFields {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (v : Val sizes A) (fids : List Nat) : Prop :=
  Val.isSingleValuedFn v ∧ ∀ f ∈ fids, ∃ w, Val.mapsTo v (Val.atom (ops.atomVal f)) w

theorem hasRecordFields_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (ops : AtomOps A) (v : Val sizes A) (fids : List Nat) :
    hasRecordFields ops (renameVal p v) fids ↔ hasRecordFields ops v fids := by
  unfold hasRecordFields
  apply and_congr (Val.isSingleValuedFn_rename p v)
  constructor
  · intro h f hf
    rcases h f hf with ⟨w, hw⟩
    refine ⟨renameVal p.inverse w, ?_⟩
    have := (Val.mapsTo_rename p v (Val.atom (ops.atomVal f)) (renameVal p.inverse w)).mp
    rw [Val.rename_atom, renameVal_right] at this
    exact this hw
  · intro h f hf
    rcases h f hf with ⟨w, hw⟩
    refine ⟨renameVal p w, ?_⟩
    have := (Val.mapsTo_rename p v (Val.atom (ops.atomVal f)) w).mpr hw
    rwa [Val.rename_atom] at this

theorem Val.mapsTo_fn_iff {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ps : List (Val sizes A × Val sizes A)) (k v : Val sizes A) :
    Val.mapsTo (Val.fn ps) k v ↔ (k, v) ∈ ps := by
  change (∃ kv ∈ ps.map (fun x => (valOut x.1, valOut x.2)), mkVal kv.1 = k ∧ mkVal kv.2 = v) ↔ (k, v) ∈ ps
  constructor
  · rintro ⟨kv, hkv, h1, h2⟩
    rcases List.mem_map.mp hkv with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [valOut_eq] at h1 h2
    subst h1; subst h2
    exact hab
  · intro hmem
    exact ⟨(valOut k, valOut v), List.mem_map_of_mem hmem, valOut_eq k, valOut_eq v⟩

private theorem nodup_fst_unique {α β : Type} :
    ∀ {ps : List (α × β)} {k : α} {v1 v2 : β},
      (ps.map Prod.fst).Nodup → (k, v1) ∈ ps → (k, v2) ∈ ps → v1 = v2
  | [], _, _, _, _, h1, _ => nomatch h1
  | (a, b) :: rest, k, v1, v2, hnd, h1, h2 => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with he1 | ht1 <;> rcases List.mem_cons.mp h2 with he2 | ht2
    · injection he1 with _ hb1; injection he2 with _ hb2; rw [hb1, hb2]
    · injection he1 with ha _; subst ha
      exact absurd (List.mem_map.mpr ⟨(k, v2), ht2, rfl⟩) hnd.1
    · injection he2 with ha _; subst ha
      exact absurd (List.mem_map.mpr ⟨(k, v1), ht1, rfl⟩) hnd.1
    · exact nodup_fst_unique hnd.2 ht1 ht2

theorem Val.fnLookup_unique {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {f k v : Val sizes A} (hm : Val.mapsTo f k v) (hu : ∀ w, Val.mapsTo f k w → w = v) :
    Val.fnLookup f k = some v := by
  classical
  unfold Val.fnLookup
  have hex : ∃ x, Val.mapsTo f k x ∧ ∀ w, Val.mapsTo f k w → w = x := ⟨v, hm, hu⟩
  simp only [hex, ↓reduceDIte]
  congr 1
  exact hu _ (Classical.choose_spec hex).1

theorem getField_recLit {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (hinj : ∀ i j, ops.atomVal i = ops.atomVal j → i = j)
    (ps : List (Nat × Val sizes A)) (hnd : (ps.map Prod.fst).Nodup)
    {f : Nat} {v : Val sizes A} (hmem : (f, v) ∈ ps) :
    getField ops (Val.fn (ps.map (fun kv => (Val.atom (ops.atomVal kv.1), kv.2)))) f = v := by
  unfold getField Val.apply
  let qps : List (Val sizes A × Val sizes A) := ps.map (fun kv => (Val.atom (ops.atomVal kv.1), kv.2))
  have hm : Val.mapsTo (Val.fn qps) (Val.atom (ops.atomVal f)) v :=
    (Val.mapsTo_fn_iff qps _ _).mpr (List.mem_map_of_mem hmem)
  have hu : ∀ w, Val.mapsTo (Val.fn qps) (Val.atom (ops.atomVal f)) w → w = v := by
    intro w hw
    rcases List.mem_map.mp ((Val.mapsTo_fn_iff qps _ _).mp hw) with ⟨⟨f', w'⟩, hf'w', heq⟩
    injection heq with hf_eq hw_eq
    have hff : f' = f := hinj f' f (Val.atom_inj hf_eq)
    subst hff; subst hw_eq
    exact nodup_fst_unique hnd hf'w' hmem
  rw [Val.fnLookup_unique hm hu]
  rfl

theorem hasRecordFields_recLit {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (hinj : ∀ i j, ops.atomVal i = ops.atomVal j → i = j)
    (ps : List (Nat × Val sizes A)) (hnd : (ps.map Prod.fst).Nodup) :
    hasRecordFields ops (Val.fn (ps.map (fun kv => (Val.atom (ops.atomVal kv.1), kv.2)))) (ps.map Prod.fst) := by
  let qps : List (Val sizes A × Val sizes A) := ps.map (fun kv => (Val.atom (ops.atomVal kv.1), kv.2))
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · intro k w1 w2 h1 h2
    rcases List.mem_map.mp ((Val.mapsTo_fn_iff qps k w1).mp h1) with ⟨⟨f1, v1⟩, hm1, heq1⟩
    rcases List.mem_map.mp ((Val.mapsTo_fn_iff qps k w2).mp h2) with ⟨⟨f2, v2⟩, hm2, heq2⟩
    injection heq1 with hk1 hv1
    injection heq2 with hk2 hv2
    have hff : f1 = f2 := hinj f1 f2 (Val.atom_inj (hk1.trans hk2.symm))
    subst hff; subst hv1; subst hv2
    exact nodup_fst_unique hnd hm1 hm2
  · intro f hf
    rcases List.mem_map.mp hf with ⟨⟨f', v'⟩, hm, heq⟩
    dsimp only at heq
    subst heq
    exact ⟨v', (Val.mapsTo_fn_iff qps _ _).mpr (List.mem_map_of_mem hm)⟩

theorem Val.mapsTo_update_iff {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {r : Val sizes A} (hfn : Val.isFn r) (k newV k' w : Val sizes A) :
    Val.mapsTo (Val.update r k newV) k' w ↔
      (k' = k ∧ w = newV ∧ ∃ old, Val.mapsTo r k old) ∨ (k' ≠ k ∧ Val.mapsTo r k' w) := by
  classical
  induction r using Quotient.ind with
  | _ rr =>
    have hsome : ∃ ps, rawFnPairs rr = some ps := by
      cases rr with
      | fn ps => exact ⟨ps, rfl⟩
      | seq xs => exact ⟨seqPairs xs, rfl⟩
      | err => cases hfn
      | atom _ => cases hfn
      | key _ => cases hfn
      | set _ => cases hfn
    rcases hsome with ⟨ps, hps⟩
    have hup : Val.update (mkVal rr) k newV =
        Val.fn (ps.map (fun kv : RawVal (Key sizes) A × RawVal (Key sizes) A =>
          (mkVal kv.1, if mkVal kv.1 = k then newV else mkVal kv.2))) := by
      unfold Val.update
      change (match rawFnPairs rr with
        | some ps => Val.fn (ps.map (fun kv : RawVal (Key sizes) A × RawVal (Key sizes) A =>
            (mkVal kv.1, if mkVal kv.1 = k then newV else mkVal kv.2)))
        | none => Val.err) = _
      rw [hps]
    have hmt : ∀ a b, Val.mapsTo (mkVal rr) a b ↔ ∃ kv ∈ ps, mkVal kv.1 = a ∧ mkVal kv.2 = b := by
      intro a b
      change (match rawFnPairs rr with
        | some ps => ∃ kv ∈ ps, mkVal kv.1 = a ∧ mkVal kv.2 = b
        | none => False) ↔ _
      rw [hps]
    change Val.mapsTo (Val.update (mkVal rr) k newV) k' w ↔
      (k' = k ∧ w = newV ∧ ∃ old, Val.mapsTo (mkVal rr) k old) ∨ (k' ≠ k ∧ Val.mapsTo (mkVal rr) k' w)
    rw [hup, Val.mapsTo_fn_iff]
    constructor
    · intro hm
      rcases List.mem_map.mp hm with ⟨kv, hkv, heq⟩
      injection heq with h1 h2
      by_cases hkk : mkVal kv.1 = k
      · left
        simp only [hkk, ↓reduceIte] at h2
        refine ⟨h1.symm.trans hkk, h2.symm, mkVal kv.2, (hmt k (mkVal kv.2)).mpr ⟨kv, hkv, hkk, rfl⟩⟩
      · right
        simp only [hkk, ↓reduceIte] at h2
        refine ⟨fun he => hkk (h1.trans he), (hmt k' w).mpr ⟨kv, hkv, h1, h2⟩⟩
    · rintro (⟨hk', hw', old, hold⟩ | ⟨hne, hmt'⟩)
      · subst hk'; subst hw'
        rcases (hmt k' old).mp hold with ⟨kv, hkv, h1, _⟩
        refine List.mem_map.mpr ⟨kv, hkv, ?_⟩
        simp only [h1, ↓reduceIte]
      · rcases (hmt k' w).mp hmt' with ⟨kv, hkv, h1, h2⟩
        refine List.mem_map.mpr ⟨kv, hkv, ?_⟩
        have hkk : mkVal kv.1 ≠ k := fun he => hne (h1.symm.trans he)
        simp only [hkk, ↓reduceIte]
        rw [h1, h2]

theorem hasRecordFields_update {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) {r : Val sizes A} {fids : List Nat}
    (hr : hasRecordFields ops r fids) (f : Nat) (newV : Val sizes A) :
    hasRecordFields ops (Val.update r (Val.atom (ops.atomVal f)) newV) fids := by
  have hfn : Val.isFn r := hr.1.1
  have hisfn : Val.isFn (Val.update r (Val.atom (ops.atomVal f)) newV) := by
    induction r using Quotient.ind with
    | _ rr =>
      cases rr with
      | fn ps => change Val.isFn (Val.fn _); rfl
      | seq xs => change Val.isFn (Val.fn _); rfl
      | err => cases hfn
      | atom _ => cases hfn
      | key _ => cases hfn
      | set _ => cases hfn
  refine ⟨⟨hisfn, ?_⟩, ?_⟩
  · intro k w1 w2 h1 h2
    rw [Val.mapsTo_update_iff hfn] at h1 h2
    rcases h1 with ⟨rfl, rfl, _⟩ | ⟨hne, hm1⟩
    · rcases h2 with ⟨_, rfl, _⟩ | ⟨hne, _⟩
      · rfl
      · exact absurd rfl hne
    · rcases h2 with ⟨rfl, _, _⟩ | ⟨_, hm2⟩
      · exact absurd rfl hne
      · exact hr.1.2 k w1 w2 hm1 hm2
  · intro fid hfid
    rcases hr.2 fid hfid with ⟨old, hold⟩
    by_cases hEq : Val.atom (sizes := sizes) (ops.atomVal fid) = Val.atom (ops.atomVal f)
    · refine ⟨newV, (Val.mapsTo_update_iff hfn _ _ _ _).mpr (Or.inl ⟨hEq, rfl, old, hEq ▸ hold⟩)⟩
    · refine ⟨old, (Val.mapsTo_update_iff hfn _ _ _ _).mpr (Or.inr ⟨hEq, hold⟩)⟩

theorem getField_update_eq {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) {r : Val sizes A} {fids : List Nat}
    (hr : hasRecordFields ops r fids) {f : Nat} (hf : f ∈ fids) (newV : Val sizes A) :
    getField ops (Val.update r (Val.atom (ops.atomVal f)) newV) f = newV := by
  unfold getField Val.apply
  have hfn := hr.1.1
  rcases hr.2 f hf with ⟨old, hold⟩
  have hm : Val.mapsTo (Val.update r (Val.atom (ops.atomVal f)) newV) (Val.atom (ops.atomVal f)) newV :=
    (Val.mapsTo_update_iff hfn _ _ _ _).mpr (Or.inl ⟨rfl, rfl, old, hold⟩)
  have hu : ∀ w, Val.mapsTo (Val.update r (Val.atom (ops.atomVal f)) newV) (Val.atom (ops.atomVal f)) w → w = newV := by
    intro w hw
    rcases (Val.mapsTo_update_iff hfn _ _ _ _).mp hw with ⟨_, rfl, _⟩ | ⟨hne, _⟩
    · rfl
    · exact absurd rfl hne
  rw [Val.fnLookup_unique hm hu]
  rfl

theorem getField_update_ne {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (hinj : ∀ i j, ops.atomVal i = ops.atomVal j → i = j)
    {r : Val sizes A} (hfn : Val.isFn r) {f f' : Nat} (hne : f' ≠ f) (newV : Val sizes A) :
    getField ops (Val.update r (Val.atom (ops.atomVal f)) newV) f' = getField ops r f' := by
  have hat_ne : Val.atom (sizes := sizes) (ops.atomVal f') ≠ Val.atom (ops.atomVal f) :=
    fun h => hne (hinj f' f (Val.atom_inj h))
  have hmt : ∀ w, Val.mapsTo (Val.update r (Val.atom (ops.atomVal f)) newV) (Val.atom (ops.atomVal f')) w ↔
      Val.mapsTo r (Val.atom (ops.atomVal f')) w := by
    intro w
    rw [Val.mapsTo_update_iff hfn]
    constructor
    · rintro (⟨he, _, _⟩ | ⟨_, hm⟩)
      · exact absurd he hat_ne
      · exact hm
    · intro hm; exact Or.inr ⟨hat_ne, hm⟩
  unfold getField Val.apply
  by_cases hex : ∃ v, Val.mapsTo r (Val.atom (ops.atomVal f')) v ∧ ∀ w, Val.mapsTo r (Val.atom (ops.atomVal f')) w → w = v
  · rcases hex with ⟨v, hv, hu⟩
    rw [Val.fnLookup_unique ((hmt v).mpr hv) (fun w hw => hu w ((hmt w).mp hw)), Val.fnLookup_unique hv hu]
  · have hex' : ¬ ∃ v, Val.mapsTo (Val.update r (Val.atom (ops.atomVal f)) newV) (Val.atom (ops.atomVal f')) v ∧
        ∀ w, Val.mapsTo (Val.update r (Val.atom (ops.atomVal f)) newV) (Val.atom (ops.atomVal f')) w → w = v := by
      rintro ⟨v, hv, hu⟩
      exact hex ⟨v, (hmt v).mp hv, fun w hw => hu w ((hmt w).mpr hw)⟩
    unfold Val.fnLookup
    simp only [hex, hex', ↓reduceDIte]

def applyFieldUpdates {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (r : Val sizes A) : List (Nat × Val sizes A) → Val sizes A
  | [] => r
  | (f, v) :: rest => applyFieldUpdates ops (Val.update r (Val.atom (ops.atomVal f)) v) rest

theorem applyFieldUpdates_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (ops : AtomOps A) :
    ∀ (r : Val sizes A) (us : List (Nat × Val sizes A)),
      applyFieldUpdates ops (renameVal p r) (us.map (fun fv => (fv.1, renameVal p fv.2))) =
        renameVal p (applyFieldUpdates ops r us)
  | _, [] => rfl
  | r, (f, v) :: rest => by
    simp only [List.map_cons, applyFieldUpdates]
    have hu := Val.update_rename p r (Val.atom (ops.atomVal f)) v
    rw [Val.rename_atom] at hu
    rw [hu]
    exact applyFieldUpdates_rename p ops _ rest

theorem hasRecordFields_applyFieldUpdates {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) {fids : List Nat} :
    ∀ {r : Val sizes A} (us : List (Nat × Val sizes A)),
      hasRecordFields ops r fids → hasRecordFields ops (applyFieldUpdates ops r us) fids
  | _, [], hr => hr
  | r, (f, v) :: rest, hr =>
    hasRecordFields_applyFieldUpdates ops rest (hasRecordFields_update ops hr f v)

theorem getField_applyFieldUpdates_not_mem {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (hinj : ∀ i j, ops.atomVal i = ops.atomVal j → i = j) {fids : List Nat} :
    ∀ {r : Val sizes A} (us : List (Nat × Val sizes A)) {f' : Nat},
      hasRecordFields ops r fids → f' ∉ us.map Prod.fst →
      getField ops (applyFieldUpdates ops r us) f' = getField ops r f'
  | _, [], _, _, _ => rfl
  | r, (f, v) :: rest, f', hr, hnm => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnm
    simp only [applyFieldUpdates]
    rw [getField_applyFieldUpdates_not_mem ops hinj rest (hasRecordFields_update ops hr f v) hnm.2]
    exact getField_update_ne ops hinj hr.1.1 hnm.1 v

theorem getField_applyFieldUpdates_mem {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (hinj : ∀ i j, ops.atomVal i = ops.atomVal j → i = j) {fids : List Nat} :
    ∀ {r : Val sizes A} (us : List (Nat × Val sizes A)) {f : Nat} {v : Val sizes A},
      hasRecordFields ops r fids → (us.map Prod.fst).Nodup → f ∈ fids → (f, v) ∈ us →
      getField ops (applyFieldUpdates ops r us) f = v
  | _, [], _, _, _, _, _, hmem => nomatch hmem
  | r, (f0, v0) :: rest, f, v, hr, hnd, hf, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [applyFieldUpdates]
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hf0 hv0
      subst hf0; subst hv0
      rw [getField_applyFieldUpdates_not_mem ops hinj rest (hasRecordFields_update ops hr f v) hnd.1]
      exact getField_update_eq ops hr hf v
    · exact getField_applyFieldUpdates_mem ops hinj rest (hasRecordFields_update ops hr f0 v0) hnd.2 hf htail

/-! ### Section 3: N-dimensional keyed maps (`MapKey` & `buildNestedMap`) -/

abbrev MaskKey {d : Nat} (sizes : Fin d → Nat) (mask : GroupMask d) :=
  { k : Key sizes // mask k.1 = true }

def maskKeys {d : Nat} (sizes : Fin d → Nat) (mask : GroupMask d) : List (MaskKey sizes mask) :=
  (List.finRange d).flatMap (fun g =>
    if h : mask g = true then
      (List.finRange (sizes g)).map (fun i => ⟨⟨g, i⟩, h⟩)
    else [])

theorem mem_maskKeys {d : Nat} {sizes : Fin d → Nat} {mask : GroupMask d}
    (k : MaskKey sizes mask) : k ∈ maskKeys sizes mask := by
  rcases k with ⟨⟨g, i⟩, hk⟩
  unfold maskKeys
  rw [List.mem_flatMap]
  refine ⟨g, List.mem_finRange g, ?_⟩
  simp only [hk, ↓reduceDIte]
  exact List.mem_map_of_mem (List.mem_finRange i)

def renameMaskKey {d : Nat} {sizes : Fin d → Nat} {mask : GroupMask d}
    (p : GroupPerm sizes) (k : MaskKey sizes mask) : MaskKey sizes mask :=
  ⟨p.toFun k.val, k.property⟩

def MapKey {d : Nat} (sizes : Fin d → Nat) : List (GroupMask d) → Type
  | [] => Unit
  | m :: ms => MaskKey sizes m × MapKey sizes ms

def renameMapKey {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) :
    {ms : List (GroupMask d)} → MapKey sizes ms → MapKey sizes ms
  | [], () => ()
  | _ :: _, (k, ks) => (renameMaskKey p k, renameMapKey p ks)

theorem renameMapKey_identity {d : Nat} {sizes : Fin d → Nat} :
    ∀ {ms : List (GroupMask d)} (k : MapKey sizes ms),
      renameMapKey GroupPerm.identity k = k
  | [], () => rfl
  | _ :: _, (⟨⟨_, _⟩, _⟩, ks) => congrArg (Prod.mk _) (renameMapKey_identity ks)

theorem renameMapKey_then {d : Nat} {sizes : Fin d → Nat} (p q : GroupPerm sizes) :
    ∀ {ms : List (GroupMask d)} (k : MapKey sizes ms),
      renameMapKey (p.then q) k = renameMapKey q (renameMapKey p k)
  | [], () => rfl
  | _ :: _, (⟨⟨_, _⟩, _⟩, ks) => congrArg (Prod.mk _) (renameMapKey_then p q ks)

theorem renameMapKey_left {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) :
    ∀ {ms : List (GroupMask d)} (k : MapKey sizes ms),
      renameMapKey p.inverse (renameMapKey p k) = k
  | [], () => rfl
  | _ :: _, (⟨⟨g, i⟩, hk⟩, ks) => by
    apply Prod.ext
    · apply Subtype.ext
      change (⟨g, (p g).invFun ((p g).toFun i)⟩ : Key sizes) = ⟨g, i⟩
      rw [(p g).left]
    · exact renameMapKey_left p ks

theorem renameMapKey_right {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes) :
    ∀ {ms : List (GroupMask d)} (k : MapKey sizes ms),
      renameMapKey p (renameMapKey p.inverse k) = k
  | [], () => rfl
  | _ :: _, (⟨⟨g, i⟩, hk⟩, ks) => by
    apply Prod.ext
    · apply Subtype.ext
      change (⟨g, (p g).toFun ((p g).invFun i)⟩ : Key sizes) = ⟨g, i⟩
      rw [(p g).right]
    · exact renameMapKey_right p ks

def mapKeyToVals {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] :
    {ms : List (GroupMask d)} → MapKey sizes ms → List (Val sizes A)
  | [], () => []
  | _ :: _, (k, ks) => Val.key k.val :: mapKeyToVals ks

theorem mapKeyToVals_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) :
    ∀ {ms : List (GroupMask d)} (k : MapKey sizes ms),
      mapKeyToVals (A := A) (renameMapKey p k) = (mapKeyToVals (A := A) k).map (renameVal p)
  | [], () => rfl
  | _ :: _, (k, ks) => by
    simp only [renameMapKey, mapKeyToVals, List.map_cons, Val.rename_key, renameMaskKey]
    rw [mapKeyToVals_rename p ks]

theorem mapKeyToVals_injective {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] :
    ∀ {ms : List (GroupMask d)} {k1 k2 : MapKey sizes ms},
      mapKeyToVals (A := A) k1 = mapKeyToVals (A := A) k2 → k1 = k2
  | [], (), (), _ => rfl
  | _ :: _, (a1, b1), (a2, b2), h => by
    simp only [mapKeyToVals, List.cons.injEq] at h
    exact Prod.ext (Subtype.ext (Val.key_inj h.1)) (mapKeyToVals_injective h.2)

def buildNestedMap {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] :
    (ms : List (GroupMask d)) → (MapKey sizes ms → Val sizes A) → Val sizes A
  | [], f => f ()
  | m :: ms, f =>
    Val.fn ((maskKeys sizes m).map (fun k => (Val.key k.val, buildNestedMap ms (fun ks => f (k, ks)))))

theorem buildNestedMap_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) :
    ∀ (ms : List (GroupMask d)) (f : MapKey sizes ms → Val sizes A),
      renameVal p (buildNestedMap ms f) =
        buildNestedMap ms (fun k => renameVal p (f (renameMapKey p.inverse k)))
  | [], _ => rfl
  | m :: ms, f => by
    unfold buildNestedMap
    rw [Val.rename_fn, List.map_map, Val.fn_eq_iff]
    intro kv
    simp only [List.mem_map, Function.comp_def]
    constructor
    · rintro ⟨k, _, rfl⟩
      refine ⟨renameMaskKey p k, mem_maskKeys _, ?_⟩
      exact Prod.ext rfl (by
        dsimp only
        rw [buildNestedMap_rename p ms]
        congr 1
        funext ks
        have hkl : renameMaskKey p.inverse (renameMaskKey p k) = k := by
          rcases k with ⟨⟨g, i⟩, hk⟩
          apply Subtype.ext
          change (⟨g, (p g).invFun ((p g).toFun i)⟩ : Key sizes) = ⟨g, i⟩
          rw [(p g).left]
        simp only [renameMapKey, hkl])
    · rintro ⟨k, _, rfl⟩
      refine ⟨renameMaskKey p.inverse k, mem_maskKeys _, ?_⟩
      apply Prod.ext
      · rcases k with ⟨⟨g, i⟩, hk⟩
        change Val.key (A := A) ⟨g, (p g).toFun ((p g).invFun i)⟩ = Val.key ⟨g, i⟩
        rw [(p g).right]
      · rw [buildNestedMap_rename p ms]
        rfl

def applyChain {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (base : Val sizes A) : List (Val sizes A) → Val sizes A
  | [] => base
  | a :: rest => applyChain (Val.apply base a) rest

theorem buildNestedMap_apply {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] :
    ∀ (ms : List (GroupMask d)) (f : MapKey sizes ms → Val sizes A) (k : MapKey sizes ms),
      applyChain (buildNestedMap ms f) (mapKeyToVals k) = f k
  | [], _, () => rfl
  | m :: ms, f, (k0, ks) => by
    simp only [mapKeyToVals, applyChain, buildNestedMap]
    let ps : List (Val sizes A × Val sizes A) :=
      (maskKeys sizes m).map (fun x => (Val.key x.val, buildNestedMap ms (fun ys => f (x, ys))))
    have hm : Val.mapsTo (Val.fn ps) (Val.key k0.val) (buildNestedMap ms (fun ys => f (k0, ys))) :=
      (Val.mapsTo_fn_iff ps _ _).mpr (List.mem_map_of_mem (mem_maskKeys k0))
    have hu : ∀ w, Val.mapsTo (Val.fn ps) (Val.key k0.val) w → w = buildNestedMap ms (fun ys => f (k0, ys)) := by
      intro w hw
      rcases List.mem_map.mp ((Val.mapsTo_fn_iff ps _ _).mp hw) with ⟨x, _, heq⟩
      injection heq with hkx hval
      have hxk : x = k0 := Subtype.ext (Val.key_inj hkx)
      subst hxk; exact hval.symm
    have hap : Val.apply (Val.fn ps) (Val.key k0.val) = buildNestedMap ms (fun ys => f (k0, ys)) := by
      unfold Val.apply; rw [Val.fnLookup_unique hm hu]; rfl
    rw [hap]
    exact buildNestedMap_apply ms (fun ys => f (k0, ys)) ks

/-! ### Section 4: Simple expression matching & De Bruijn shift -/

def isSimple {d : Nat} {V : Type} : Expr d V → Bool
  | .atom _ => true
  | .var _ => true
  | .localVar _ => true
  | .fnApp f a => isSimple f && isSimple a
  | _ => false

def exprEqSimple {d : Nat} {V : Type} [DecidableEq V] : Expr d V → Expr d V → Bool
  | .atom a, .atom b => decide (a = b)
  | .var u, .var v => decide (u = v)
  | .localVar i, .localVar j => decide (i = j)
  | .fnApp f1 a1, .fnApp f2 a2 => exprEqSimple f1 f2 && exprEqSimple a1 a2
  | _, _ => false

theorem exprEqSimple_sound {d : Nat} {V : Type} [DecidableEq V] :
    ∀ {a b : Expr d V}, exprEqSimple a b = true → a = b
  | .atom _, .atom _, h => by simp only [exprEqSimple, decide_eq_true_eq] at h; rw [h]
  | .var _, .var _, h => by simp only [exprEqSimple, decide_eq_true_eq] at h; rw [h]
  | .localVar _, .localVar _, h => by simp only [exprEqSimple, decide_eq_true_eq] at h; rw [h]
  | .fnApp _ _, .fnApp _ _, h => by
    simp only [exprEqSimple, Bool.and_eq_true] at h
    rw [exprEqSimple_sound h.1, exprEqSimple_sound h.2]

def listExprEqSimple {d : Nat} {V : Type} [DecidableEq V] : List (Expr d V) → List (Expr d V) → Bool
  | [], [] => true
  | a :: xs, b :: ys => exprEqSimple a b && listExprEqSimple xs ys
  | _, _ => false

theorem listExprEqSimple_sound {d : Nat} {V : Type} [DecidableEq V] :
    ∀ {xs ys : List (Expr d V)}, listExprEqSimple xs ys = true → xs = ys
  | [], [], _ => rfl
  | a :: xs, b :: ys, h => by
    simp only [listExprEqSimple, Bool.and_eq_true] at h
    rw [exprEqSimple_sound h.1, listExprEqSimple_sound h.2]

def shiftSimple {d : Nat} {V : Type} (delta : Nat) : Expr d V → Expr d V
  | .localVar i => .localVar (i + delta)
  | .fnApp f a => .fnApp (shiftSimple delta f) (shiftSimple delta a)
  | e => e

theorem evalExpr_shiftSimple {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (sE tE : EquivRule.State V sizes A)
    (env1 env2 : Env sizes A) (delta : Nat)
    (henv : ∀ i, env2 (i + delta) = env1 i) :
    ∀ (e : Expr d V), isSimple e = true →
      evalExpr ops sE tE env2 (shiftSimple delta e) = evalExpr ops sE tE env1 e
  | .atom _, _ => rfl
  | .var _, _ => rfl
  | .localVar i, _ => henv i
  | .fnApp f a, h => by
    simp only [isSimple, Bool.and_eq_true] at h
    simp only [shiftSimple, evalExpr]
    rw [evalExpr_shiftSimple ops sE tE env1 env2 delta henv f h.1,
        evalExpr_shiftSimple ops sE tE env1 env2 delta henv a h.2]

def applyChainExpr {d : Nat} {V : Type} (base : Expr d V) : List (Expr d V) → Expr d V
  | [] => base
  | a :: rest => applyChainExpr (.fnApp base a) rest

theorem evalExpr_applyChainExpr {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (sE tE : EquivRule.State V sizes A) (env : Env sizes A) :
    ∀ (base : Expr d V) (args : List (Expr d V)),
      evalExpr ops sE tE env (applyChainExpr base args) =
        applyChain (evalExpr ops sE tE env base) (args.map (evalExpr ops sE tE env))
  | _, [] => rfl
  | base, a :: rest => evalExpr_applyChainExpr ops sE tE env (.fnApp base a) rest

def listNodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNodupNat xs

theorem listNodupNat_sound : ∀ {xs : List Nat}, listNodupNat xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, listNodupNat_sound h.2⟩
    have hc : xs.contains x = true := List.elem_eq_true_of_mem hm
    rw [h.1] at hc; cases hc

/-! ### Section 5: Semantics, State, Schemas, and Invariant Specs -/

structure Semantics (d : Nat) (sizes : Fin d → Nat) (A : Type) [HasNatAtom A] where
  ops : EquivRule.AtomOps A
  atomVal_inj : ∀ i j, ops.atomVal i = ops.atomVal j → i = j
  valRank : RawVal (Key sizes) A → Nat

structure MapSchema (d : Nat) where
  keyGroups : List (GroupMask d)

inductive VarRole (CoreVar MapId MsgSetId : Type) where
  | core (cv : CoreVar)
  | map (mid : MapId)
  | msgSet (msid : MsgSetId)

structure SourceSpec (MsgSetId : Type) where
  msid : MsgSetId
  tagField : Nat
  tagAtom : Nat
  keyFields : List Nat
  valField : Nat

inductive KeySlotSpec where
  | mapKey (idx : Nat)
  | constAtom (atomId : Nat)

structure OneShotSpec (MapId : Type) where
  mapId : MapId
  guardField : Option Nat
  freshAtom : Nat
  sourceIdx : Nat
  keyMatch : List KeySlotSpec

inductive MapKeyBinding where
  | mapKey (idx : Nat)
  | entryField (fid : Nat)

structure ProvMapSpec (MapId : Type) where
  mapId : MapId
  sourceIdx : Nat
  activeField : Nat
  sentinelAtom : Nat
  valField : Nat
  recordFields : List Nat
  keyBindings : List MapKeyBinding

structure DerivedSpec (MsgSetId : Type) where
  msid : MsgSetId
  sourceIdx : Nat
  tagField : Nat
  tagAtom : Nat
  keyFields : List Nat
  activeField : Option Nat
  sentinelAtom : Option Nat
  valField : Nat

structure FDInvSpec (MapId MsgSetId : Type) where
  sources : List (SourceSpec MsgSetId)
  oneShots : List (OneShotSpec MapId)
  provMaps : List (ProvMapSpec MapId)
  derived : List (DerivedSpec MsgSetId)

/-! ### Section 6: Operations IR (Init, Step, ChooseSite, Obs) -/

inductive MapInit (d : Nat) (FullVar : Type) where
  | expr (e : Expr d FullVar)
  | constRec (fields : List (Nat × Expr d FullVar))

inductive ChooseJust where
  | source (srcIdx : Nat)
  | derived (drIdx : Nat)

structure KeyedChooseSite (d : Nat) (FullVar MsgSetId : Type) where
  msid : MsgSetId
  tagField : Nat
  tagAtom : Nat
  keyFields : List Nat
  keyExprs : List (Expr d FullVar)
  activeFieldNeq : Option (Nat × Nat)
  extraPred : Form d FullVar
  projField : Nat
  condExpr : Option (Expr d FullVar × Nat)
  fallbackExpr : Expr d FullVar
  just : ChooseJust

inductive StepItem (d : Nat) (FullVar MapId MsgSetId : Type) where
  | bindSet (sp : SetPred d FullVar)
  | bindMsg (msid : MsgSetId)
  | letExpr (e : Expr d FullVar)
  | guard (f : Form d FullVar)
  | guardKeyAbsent (msid : MsgSetId) (tagField tagAtom : Nat) (keyFields : List Nat) (keyExprs : List (Expr d FullVar))
  | guardMsgTag (localIdx : Nat) (tagField tagAtom : Nat)
  | guardOneShot (osIdx : Nat) (keyExprs : List (Expr d FullVar))
  | guardNeqAtom (e : Expr d FullVar) (atomId : Nat)
  | guardInMapDom (mid : MapId) (keyExprs : List (Expr d FullVar))
  | choose (site : KeyedChooseSite d FullVar MsgSetId)

inductive ProvUpdateJust where
  | untouched
  | resetSentinel
  | fromSourceMsg (birthDepth : Nat)

inductive MapStep (d : Nat) (FullVar : Type) where
  | keep
  | setEntry (keyExprs : List (Expr d FullVar)) (valExpr : Expr d FullVar)
  | updateFields (keyExprs : List (Expr d FullVar)) (updates : List (Nat × Expr d FullVar)) (provJust : ProvUpdateJust)

inductive SourceAddJust where
  | diffTag
  | byKeyAbsent
  | byOneShot (osIdx : Nat)

inductive DerivedAddJust (d : Nat) (FullVar : Type) where
  | diffTag
  | inactiveSentinel
  | fromProvMap (pmIdx : Nat) (keyExprs : List (Expr d FullVar))
  | fromSourceMsg (birthDepth : Nat)

structure RecAdd (d : Nat) (FullVar : Type) where
  fields : List (Nat × Expr d FullVar)
  srcJusts : List SourceAddJust
  drJusts : List (DerivedAddJust d FullVar)

structure InitBranch (d : Nat) (FullVar MapId : Type) where
  bounds : List (SetPred d FullVar)
  guard : Form d FullVar
  mapInits : MapId → MapInit d FullVar

structure StepBranch (d : Nat) (FullVar MapId MsgSetId : Type) where
  items : List (StepItem d FullVar MapId MsgSetId)
  coreForm : Form d FullVar
  mapSteps : MapId → MapStep d FullVar
  msgAdds : MsgSetId → Option (RecAdd d FullVar)

structure ObsSpec (d : Nat) (FullVar MsgSetId : Type) where
  choices : List (KeyedChooseSite d FullVar MsgSetId)
  form : Form d FullVar

structure Operations (d : Nat) (FullVar CoreVar MapId MsgSetId InitB StepB : Type) where
  mapSchema : MapId → MapSchema d
  varRole : FullVar → VarRole CoreVar MapId MsgSetId
  mapVar : MapId → FullVar
  inv : FDInvSpec MapId MsgSetId
  initBranch : InitB → InitBranch d FullVar MapId
  stepBranch : StepB → StepBranch d FullVar MapId MsgSetId
  observation : ObsSpec d FullVar MsgSetId
  initObservation : ObsSpec d FullVar MsgSetId := ⟨[], .truth true⟩
  constraintTest : ObsSpec d FullVar MsgSetId := ⟨[], .truth true⟩
  actionConstraintForm : Form d FullVar := .truth true
  actionObsForm : Form d FullVar := .truth true

/-! ### Section 7: Decidable Kernel Checker (`checkOpsValid`) -/

structure StepFacts (d : Nat) (FullVar MapId MsgSetId : Type) where
  depth : Nat := 0
  msgLocals : List (Nat × MsgSetId) := []
  msgTags : List (Nat × Nat × Nat) := []
  keyAbsents : List (Nat × MsgSetId × Nat × Nat × List Nat × List (Expr d FullVar)) := []
  oneShots : List (Nat × Nat × List (Expr d FullVar)) := []
  neqAtoms : List (Nat × Expr d FullVar × Nat) := []
  inMapDoms : List (Nat × MapId × List (Expr d FullVar)) := []

def lookupFieldExpr {d : Nat} {V : Type} (fields : List (Nat × Expr d V)) (fid : Nat) : Option (Expr d V) :=
  (fields.find? (fun kv => kv.1 == fid)).map Prod.snd

theorem lookupFieldExpr_mem {d : Nat} {V : Type} :
    ∀ {fields : List (Nat × Expr d V)} {fid : Nat} {e : Expr d V},
      lookupFieldExpr fields fid = some e → (fid, e) ∈ fields
  | [], _, _, h => by simp [lookupFieldExpr] at h
  | (f, v) :: rest, fid, e, h => by
    unfold lookupFieldExpr at h
    simp only [List.find?] at h
    cases hbeq : (f == fid) with
    | true =>
      simp only [hbeq, Option.map_some, Option.some.injEq] at h
      have hf : f = fid := eq_of_beq hbeq
      subst hf; subst h
      exact List.mem_cons_self ..
    | false =>
      simp only [hbeq] at h
      exact List.mem_cons_of_mem _ (lookupFieldExpr_mem h)

def collectFieldExprs {d : Nat} {V : Type} (fields : List (Nat × Expr d V)) (fids : List Nat) : Option (List (Expr d V)) :=
  fids.mapM (lookupFieldExpr fields)

def evalKeySlotExpr {d : Nat} {V : Type} (keyExprs : List (Expr d V)) : KeySlotSpec → Option (Expr d V)
  | .mapKey i => keyExprs[i]?
  | .constAtom a => some (.atom a)

def evalMapKeyBindingExpr {d : Nat} {V : Type} (mapVar : V) (keyExprs : List (Expr d V)) :
    MapKeyBinding → Option (Expr d V)
  | .mapKey i => keyExprs[i]?
  | .entryField f => some (.fnApp (applyChainExpr (.var mapVar) keyExprs) (.atom f))

def checkChooseSiteValid {d : Nat} {FullVar MapId MsgSetId : Type}
    [DecidableEq FullVar] [DecidableEq MsgSetId]
    (inv : FDInvSpec MapId MsgSetId) (facts : StepFacts d FullVar MapId MsgSetId)
    (site : KeyedChooseSite d FullVar MsgSetId) : Bool :=
  match site.just with
  | .source srcIdx =>
    match inv.sources[srcIdx]? with
    | none => false
    | some src =>
      decide (site.msid = src.msid) &&
      (site.tagField == src.tagField) &&
      (site.tagAtom == src.tagAtom) &&
      (site.keyFields == src.keyFields) &&
      (site.projField == src.valField) &&
      (site.keyExprs.length == src.keyFields.length)
  | .derived drIdx =>
    match inv.derived[drIdx]? with
    | none => false
    | some dr =>
      let shapeOk :=
        decide (site.msid = dr.msid) &&
        (site.tagField == dr.tagField) &&
        (site.tagAtom == dr.tagAtom) &&
        (site.keyFields == dr.keyFields) &&
        (site.projField == dr.valField) &&
        (site.keyExprs.length == dr.keyFields.length)
      let activeOk :=
        match dr.activeField, dr.sentinelAtom with
        | some af, some sa =>
          let byPred :=
            match site.activeFieldNeq with
            | some (af', sa') => (af' == af) && (sa' == sa)
            | none => false
          let byCond :=
            match site.condExpr with
            | some (condE, condSa) =>
              (condSa == sa) &&
              (site.keyFields.zip site.keyExprs).any (fun (kf, ke) => (kf == af) && exprEqSimple condE ke)
            | none => false
          let byFact :=
            facts.neqAtoms.any (fun (atD, fe, fsa) =>
              (fsa == sa) && isSimple fe &&
              (site.keyFields.zip site.keyExprs).any (fun (kf, ke) =>
                (kf == af) && exprEqSimple (shiftSimple (facts.depth - atD) fe) ke))
          byPred || byCond || byFact
        | none, _ => true
        | some _, none => true
      shapeOk && activeOk

def checkStepItems {d : Nat} {FullVar MapId MsgSetId : Type}
    [DecidableEq FullVar] [DecidableEq MsgSetId]
    (inv : FDInvSpec MapId MsgSetId) :
    StepFacts d FullVar MapId MsgSetId → List (StepItem d FullVar MapId MsgSetId) →
    Option (StepFacts d FullVar MapId MsgSetId)
  | facts, [] => some facts
  | facts, item :: rest =>
    match item with
    | .bindSet _ => checkStepItems inv { facts with depth := facts.depth + 1 } rest
    | .bindMsg msid =>
      checkStepItems inv { facts with depth := facts.depth + 1, msgLocals := (facts.depth, msid) :: facts.msgLocals } rest
    | .letExpr _ => checkStepItems inv { facts with depth := facts.depth + 1 } rest
    | .guard _ => checkStepItems inv facts rest
    | .guardKeyAbsent msid tf ta kfs kes =>
      checkStepItems inv { facts with keyAbsents := (facts.depth, msid, tf, ta, kfs, kes) :: facts.keyAbsents } rest
    | .guardMsgTag lidx tf ta =>
      if lidx < facts.depth then
        let bd := facts.depth - 1 - lidx
        checkStepItems inv { facts with msgTags := (bd, tf, ta) :: facts.msgTags } rest
      else none
    | .guardOneShot osIdx kes =>
      checkStepItems inv { facts with oneShots := (facts.depth, osIdx, kes) :: facts.oneShots } rest
    | .guardNeqAtom e a =>
      checkStepItems inv { facts with neqAtoms := (facts.depth, e, a) :: facts.neqAtoms } rest
    | .guardInMapDom mid kes =>
      checkStepItems inv { facts with inMapDoms := (facts.depth, mid, kes) :: facts.inMapDoms } rest
    | .choose site =>
      if checkChooseSiteValid inv facts site then
        checkStepItems inv { facts with depth := facts.depth + 1 } rest
      else none

def checkNonFreshWrite {d : Nat} {FullVar MapId : Type} [DecidableEq FullVar]
    (os : OneShotSpec MapId) (ms : MapStep d FullVar) : Option (List (Expr d FullVar)) :=
  match ms, os.guardField with
  | .setEntry kes (.atom a), none => if a != os.freshAtom then some kes else none
  | .updateFields kes us _, some gf =>
    if listNodupNat (us.map Prod.fst) then
      match lookupFieldExpr us gf with
      | some (.atom a) => if a != os.freshAtom then some kes else none
      | _ => none
    else none
  | _, _ => none

def checkOneShotMapStepPreserved {d : Nat} {FullVar MapId : Type} [DecidableEq FullVar]
    (os : OneShotSpec MapId) (ms : MapStep d FullVar) : Bool :=
  match ms, os.guardField with
  | .keep, _ => true
  | .setEntry _ (.atom a), none => a != os.freshAtom
  | .updateFields _ us _, some gf =>
    listNodupNat (us.map Prod.fst) &&
    match lookupFieldExpr us gf with
    | none => true
    | some (.atom a) => a != os.freshAtom
    | some _ => false
  | _, _ => false

def checkProvMapStep {d : Nat} {FullVar MapId MsgSetId : Type}
    [DecidableEq FullVar] [DecidableEq MsgSetId]
    (inv : FDInvSpec MapId MsgSetId) (facts : StepFacts d FullVar MapId MsgSetId)
    (pm : ProvMapSpec MapId) (ms : MapStep d FullVar) : Bool :=
  match ms with
  | .keep => true
  | .setEntry _ _ => false
  | .updateFields kes us just =>
    listNodupNat (us.map Prod.fst) &&
    match just with
    | .untouched =>
      let tracked : List Nat :=
        pm.activeField :: pm.valField :: pm.keyBindings.filterMap (fun b => match b with | .entryField f => some f | .mapKey _ => none)
      us.all (fun (f, _) => !tracked.contains f)
    | .resetSentinel =>
      pm.recordFields.contains pm.activeField &&
      match lookupFieldExpr us pm.activeField with
      | some (.atom a) => a == pm.sentinelAtom
      | _ => false
    | .fromSourceMsg bd =>
      match inv.sources[pm.sourceIdx]? with
      | none => false
      | some src =>
        (bd < facts.depth) &&
        facts.msgLocals.any (fun (b, mid) => b == bd && decide (mid = src.msid)) &&
        facts.msgTags.any (fun (b, tf, ta) => b == bd && tf == src.tagField && ta == src.tagAtom) &&
        let lidx := facts.depth - 1 - bd
        let msgFieldE := fun fid => Expr.fnApp (.localVar lidx) (.atom fid)
        (pm.keyBindings.length == src.keyFields.length) &&
        (pm.keyBindings.zip src.keyFields).all (fun (kb, skf) =>
          match kb with
          | .mapKey i =>
            match kes[i]? with
            | some ke => exprEqSimple ke (msgFieldE skf)
            | none => false
          | .entryField ef =>
            pm.recordFields.contains ef &&
            match lookupFieldExpr us ef with
            | some ue => exprEqSimple ue (msgFieldE skf)
            | none => false) &&
        pm.recordFields.contains pm.valField &&
        match lookupFieldExpr us pm.valField with
        | some ve => exprEqSimple ve (msgFieldE src.valField)
        | none => false

def checkOneShotRecAdd {d : Nat} {FullVar MapId MsgSetId : Type}
    [DecidableEq FullVar] [DecidableEq MapId] [DecidableEq MsgSetId]
    (os : OneShotSpec MapId) (src : SourceSpec MsgSetId)
    (facts : StepFacts d FullVar MapId MsgSetId)
    (mapSteps : MapId → MapStep d FullVar)
    (rec : RecAdd d FullVar) : Bool :=
  match lookupFieldExpr rec.fields src.tagField with
  | some (.atom t) =>
    if t != src.tagAtom then true
    else
      match collectFieldExprs rec.fields src.keyFields with
      | none => false
      | some rkes =>
        let byDisjointConst :=
          (os.keyMatch.zip rkes).any (fun (ks, rke) =>
            match ks with
            | .mapKey _ => false
            | .constAtom a =>
              (match rke with | .atom b => b != a | _ => false) ||
              facts.neqAtoms.any (fun (atD, fe, fa) =>
                (fa == a) && isSimple fe && exprEqSimple (shiftSimple (facts.depth - atD) fe) rke))
        let byClearsSameKey :=
          match checkNonFreshWrite os (mapSteps os.mapId) with
          | none => false
          | some wkes =>
            match os.keyMatch.mapM (evalKeySlotExpr wkes) with
            | none => false
            | some expected => listExprEqSimple rkes expected
        byDisjointConst || byClearsSameKey
  | _ => false

def checkSourceRecAdd {d : Nat} {FullVar MapId MsgSetId : Type}
    [DecidableEq FullVar] [DecidableEq MsgSetId]
    (inv : FDInvSpec MapId MsgSetId) (facts : StepFacts d FullVar MapId MsgSetId)
    (msid : MsgSetId) (srcIdx : Nat) (src : SourceSpec MsgSetId)
    (rec : RecAdd d FullVar) (just : SourceAddJust) : Bool :=
  if msid != src.msid then true
  else
    match just with
    | .diffTag =>
      match lookupFieldExpr rec.fields src.tagField with
      | some (.atom t) => t != src.tagAtom
      | _ => false
    | .byKeyAbsent =>
      match lookupFieldExpr rec.fields src.tagField, collectFieldExprs rec.fields src.keyFields with
      | some (.atom t), some rkes =>
        (t == src.tagAtom) &&
        facts.keyAbsents.any (fun (atD, m', tf, ta, kfs, kes) =>
          decide (m' = src.msid) && (tf == src.tagField) && (ta == src.tagAtom) &&
          (kfs == src.keyFields) && kes.all isSimple &&
          listExprEqSimple (kes.map (shiftSimple (facts.depth - atD))) rkes)
      | _, _ => false
    | .byOneShot osIdx =>
      match inv.oneShots[osIdx]?, lookupFieldExpr rec.fields src.tagField, collectFieldExprs rec.fields src.keyFields with
      | some os, some (.atom t), some rkes =>
        (os.sourceIdx == srcIdx) && (t == src.tagAtom) &&
        facts.oneShots.any (fun (atD, o', kes) =>
          (o' == osIdx) && kes.all isSimple &&
          match os.keyMatch.mapM (evalKeySlotExpr (kes.map (shiftSimple (facts.depth - atD)))) with
          | some expected => listExprEqSimple expected rkes
          | none => false)
      | _, _, _ => false

def checkDerivedRecAdd {d : Nat} {FullVar MapId MsgSetId : Type}
    [DecidableEq FullVar] [DecidableEq MapId] [DecidableEq MsgSetId]
    (mapVar : MapId → FullVar)
    (inv : FDInvSpec MapId MsgSetId) (facts : StepFacts d FullVar MapId MsgSetId)
    (msid : MsgSetId) (dr : DerivedSpec MsgSetId)
    (rec : RecAdd d FullVar) (just : DerivedAddJust d FullVar) : Bool :=
  if msid != dr.msid then true
  else
    match just with
    | .diffTag =>
      match lookupFieldExpr rec.fields dr.tagField with
      | some (.atom t) => t != dr.tagAtom
      | _ => false
    | .inactiveSentinel =>
      match dr.activeField, dr.sentinelAtom with
      | some af, some sa =>
        match lookupFieldExpr rec.fields af with
        | some (.atom a) => a == sa
        | _ => false
      | _, _ => false
    | .fromProvMap pmIdx kes =>
      match inv.provMaps[pmIdx]?, collectFieldExprs rec.fields dr.keyFields, lookupFieldExpr rec.fields dr.valField with
      | some pm, some rkes, some rve =>
        (pm.sourceIdx == dr.sourceIdx) &&
        facts.inMapDoms.any (fun (atD, mid, dkes) =>
          decide (mid = pm.mapId) && dkes.all isSimple &&
          listExprEqSimple (dkes.map (shiftSimple (facts.depth - atD))) kes) &&
        let mvar := mapVar pm.mapId
        let entryE := applyChainExpr (.var mvar) kes
        let activeMatch :=
          match dr.activeField, dr.sentinelAtom with
          | some daf, some dsa =>
            (dsa == pm.sentinelAtom) &&
            match lookupFieldExpr rec.fields daf with
            | some rae => exprEqSimple rae (.fnApp entryE (.atom pm.activeField))
            | none => false
          | _, _ => false
        let keysMatch :=
          match pm.keyBindings.mapM (evalMapKeyBindingExpr mvar kes) with
          | some expected => listExprEqSimple rkes expected
          | none => false
        activeMatch && keysMatch && exprEqSimple rve (.fnApp entryE (.atom pm.valField))
      | _, _, _ => false
    | .fromSourceMsg bd =>
      match inv.sources[dr.sourceIdx]?, collectFieldExprs rec.fields dr.keyFields, lookupFieldExpr rec.fields dr.valField with
      | some src, some rkes, some rve =>
        (bd < facts.depth) &&
        facts.msgLocals.any (fun (b, mid) => b == bd && decide (mid = src.msid)) &&
        facts.msgTags.any (fun (b, tf, ta) => b == bd && tf == src.tagField && ta == src.tagAtom) &&
        let lidx := facts.depth - 1 - bd
        let msgFieldE := fun fid => Expr.fnApp (.localVar lidx) (.atom fid)
        listExprEqSimple rkes (src.keyFields.map msgFieldE) &&
        exprEqSimple rve (msgFieldE src.valField)
      | _, _, _ => false

def checkRecAdd {d : Nat} {FullVar MapId MsgSetId : Type}
    [DecidableEq FullVar] [DecidableEq MapId] [DecidableEq MsgSetId]
    (mapVar : MapId → FullVar) (inv : FDInvSpec MapId MsgSetId)
    (facts : StepFacts d FullVar MapId MsgSetId)
    (mapSteps : MapId → MapStep d FullVar)
    (msid : MsgSetId) (rec : RecAdd d FullVar) : Bool :=
  listNodupNat (rec.fields.map Prod.fst) &&
  (rec.srcJusts.length == inv.sources.length) &&
  (rec.drJusts.length == inv.derived.length) &&
  ((List.range inv.sources.length).zip (inv.sources.zip rec.srcJusts)).all (fun (idx, (src, j)) =>
    checkSourceRecAdd inv facts msid idx src rec j) &&
  (inv.oneShots.all (fun os =>
    match inv.sources[os.sourceIdx]? with
    | none => false
    | some src => if msid != src.msid then true else checkOneShotRecAdd os src facts mapSteps rec)) &&
  (inv.derived.zip rec.drJusts).all (fun (dr, j) =>
    checkDerivedRecAdd mapVar inv facts msid dr rec j)

def checkInitBranchValid {d : Nat} {FullVar MapId MsgSetId : Type}
    (inv : FDInvSpec MapId MsgSetId) (ib : InitBranch d FullVar MapId) : Bool :=
  inv.provMaps.all (fun pm =>
    match ib.mapInits pm.mapId with
    | .constRec fields =>
      listNodupNat (fields.map Prod.fst) &&
      (fields.map Prod.fst == pm.recordFields) &&
      match lookupFieldExpr fields pm.activeField with
      | some (.atom a) => a == pm.sentinelAtom
      | _ => false
    | .expr _ => false)

def checkStepBranchValid {d : Nat} {FullVar MapId MsgSetId : Type}
    [DecidableEq FullVar] [DecidableEq MapId] [DecidableEq MsgSetId]
    (mapVar : MapId → FullVar) (allMsgs : List MsgSetId)
    (inv : FDInvSpec MapId MsgSetId) (sb : StepBranch d FullVar MapId MsgSetId) : Bool :=
  match checkStepItems inv {} sb.items with
  | none => false
  | some facts =>
    inv.oneShots.all (fun os => checkOneShotMapStepPreserved os (sb.mapSteps os.mapId)) &&
    inv.provMaps.all (fun pm => checkProvMapStep inv facts pm (sb.mapSteps pm.mapId)) &&
    allMsgs.all (fun msid =>
      match sb.msgAdds msid with
      | none => true
      | some rec => checkRecAdd mapVar inv facts sb.mapSteps msid rec)

def checkObsSpecValid {d : Nat} {FullVar MapId MsgSetId : Type}
    [DecidableEq FullVar] [DecidableEq MsgSetId]
    (inv : FDInvSpec MapId MsgSetId) :
    StepFacts d FullVar MapId MsgSetId → List (KeyedChooseSite d FullVar MsgSetId) → Bool
  | _, [] => true
  | facts, s :: rest =>
    checkChooseSiteValid inv facts s && checkObsSpecValid inv { facts with depth := facts.depth + 1 } rest

def checkInvWellFormed {d : Nat} {MapId MsgSetId : Type}
    (mapSchema : MapId → MapSchema d) (inv : FDInvSpec MapId MsgSetId) : Bool :=
  inv.oneShots.all (fun os =>
    os.sourceIdx < inv.sources.length &&
    (List.range (mapSchema os.mapId).keyGroups.length).all (fun i =>
      os.keyMatch.any (fun ks => match ks with | .mapKey j => j == i | .constAtom _ => false))) &&
  inv.provMaps.all (fun pm => pm.sourceIdx < inv.sources.length) &&
  inv.derived.all (fun dr => dr.sourceIdx < inv.sources.length)

def checkOpsValid {d : Nat} {FullVar CoreVar MapId MsgSetId InitB StepB : Type}
    [DecidableEq FullVar] [DecidableEq MapId] [DecidableEq MsgSetId]
    (ops : Operations d FullVar CoreVar MapId MsgSetId InitB StepB)
    (allMaps : List MapId) (allMsgs : List MsgSetId)
    (allIB : List InitB) (allB : List StepB) : Bool :=
  allMaps.all (fun mid =>
    match ops.varRole (ops.mapVar mid) with
    | .map mid' => decide (mid' = mid)
    | _ => false) &&
  checkInvWellFormed ops.mapSchema ops.inv &&
  allIB.all (fun ib => checkInitBranchValid ops.inv (ops.initBranch ib)) &&
  allB.all (fun b => checkStepBranchValid ops.mapVar allMsgs ops.inv (ops.stepBranch b)) &&
  checkObsSpecValid ops.inv {} (ops.observation.choices) &&
  checkObsSpecValid ops.inv {} (ops.initObservation.choices) &&
  checkObsSpecValid ops.inv {} (ops.constraintTest.choices)

/-! ### Section 8: Model, State Bridge, and Semantics -/

structure Model (d : Nat) (sizes : Fin d → Nat)
    (FullVar CoreVar MapId MsgSetId InitB StepB A : Type)
    [HasNatAtom A] [DecidableEq FullVar] [DecidableEq MapId] [DecidableEq MsgSetId] where
  ops : Operations d FullVar CoreVar MapId MsgSetId InitB StepB
  sem : Semantics d sizes A
  allMaps : List MapId
  completeMaps : ∀ m, m ∈ allMaps
  allMsgs : List MsgSetId
  completeMsgs : ∀ ms, ms ∈ allMsgs
  allIB : List InitB
  completeIB : ∀ ib, ib ∈ allIB
  allB : List StepB
  completeB : ∀ b, b ∈ allB
  opsValid : checkOpsValid ops allMaps allMsgs allIB allB = true

namespace Model
variable {d : Nat} {sizes : Fin d → Nat}
  {FullVar CoreVar MapId MsgSetId InitB StepB A : Type}
  [HasNatAtom A] [DecidableEq FullVar] [DecidableEq MapId] [DecidableEq MsgSetId]
  (m : Model d sizes FullVar CoreVar MapId MsgSetId InitB StepB A)

structure RState where
  core : EquivRule.State CoreVar sizes A
  maps : ∀ mid : MapId, MapKey sizes (m.ops.mapSchema mid).keyGroups → Val sizes A
  msgs : MsgSetId → Val sizes A

def renameFD (p : GroupPerm sizes) (s : m.RState) : m.RState where
  core := EquivRule.renameState p s.core
  maps := fun mid k => renameVal p (s.maps mid (renameMapKey p.inverse k))
  msgs := fun msid => renameVal p (s.msgs msid)

theorem renameFD_identity (s : m.RState) : m.renameFD GroupPerm.identity s = s := by
  cases s with
  | mk c mp ms =>
    unfold renameFD
    congr 1
    · exact renameState_identity c
    · funext mid k
      have hk : renameMapKey GroupPerm.identity.inverse k = k := by
        have hinv : (GroupPerm.identity (sizes := sizes)).inverse = GroupPerm.identity := rfl
        rw [hinv]; exact renameMapKey_identity k
      rw [hk, renameVal_identity]
    · funext msid; exact renameVal_identity (ms msid)

theorem renameFD_then (p q : GroupPerm sizes) (s : m.RState) :
    m.renameFD (p.then q) s = m.renameFD q (m.renameFD p s) := by
  cases s with
  | mk c mp ms =>
    unfold renameFD
    congr 1
    · exact renameState_then p q c
    · funext mid k
      have hk : renameMapKey (p.then q).inverse k = renameMapKey p.inverse (renameMapKey q.inverse k) := by
        have hi : (p.then q).inverse = q.inverse.then p.inverse := rfl
        rw [hi]; exact renameMapKey_then q.inverse p.inverse k
      rw [hk, renameVal_then]
    · funext msid; exact renameVal_then p q (ms msid)

theorem renameFD_inverse (p : GroupPerm sizes) (s : m.RState) :
    m.renameFD p.inverse (m.renameFD p s) = s := by
  rw [← m.renameFD_then p p.inverse s, GroupPerm.then_inverse]
  exact m.renameFD_identity s

def toEquivState (s : m.RState) : EquivRule.State FullVar sizes A :=
  fun v => match m.ops.varRole v with
    | .core cv => s.core cv
    | .map mid => buildNestedMap (m.ops.mapSchema mid).keyGroups (s.maps mid)
    | .msgSet msid => s.msgs msid

theorem toEquivState_rename (p : GroupPerm sizes) (s : m.RState) :
    m.toEquivState (m.renameFD p s) = EquivRule.renameState p (m.toEquivState s) := by
  funext v
  dsimp only [toEquivState, EquivRule.renameState, renameFD]
  cases h : m.ops.varRole v with
  | core cv => rfl
  | map mid => exact (buildNestedMap_rename p _ _).symm
  | msgSet msid => rfl

theorem toEquivState_mapVar (s : m.RState) (mid : MapId) :
    m.toEquivState s (m.ops.mapVar mid) = buildNestedMap (m.ops.mapSchema mid).keyGroups (s.maps mid) := by
  have hv := m.opsValid
  simp only [checkOpsValid, Bool.and_eq_true] at hv
  have hm := List.all_eq_true.mp hv.1.1.1.1.1.1 mid (m.completeMaps mid)
  unfold toEquivState
  cases hr : m.ops.varRole (m.ops.mapVar mid) with
  | core _ => rw [hr] at hm; cases hm
  | msgSet _ => rw [hr] at hm; cases hm
  | map mid' =>
    rw [hr, decide_eq_true_eq] at hm
    subst hm; rfl

/-! ### Section 9: Inductive Invariants & Equivariance -/

def entryVal (v : Val sizes A) : Option Nat → Val sizes A
  | none => v
  | some f => getField m.sem.ops v f

def evalKeySlot (ks : List (Val sizes A)) : KeySlotSpec → Val sizes A
  | .mapKey i => ks.getD i Val.err
  | .constAtom a => Val.atom (m.sem.ops.atomVal a)

def evalMapKeyBinding (ks : List (Val sizes A)) (entry : Val sizes A) : MapKeyBinding → Val sizes A
  | .mapKey i => ks.getD i Val.err
  | .entryField f => getField m.sem.ops entry f

def isActiveEntry (entry : Val sizes A) (af sa : Option Nat) : Prop :=
  match af, sa with
  | some f, some s => getField m.sem.ops entry f ≠ Val.atom (m.sem.ops.atomVal s)
  | _, _ => True

def holdsSource (s : m.RState) (src : SourceSpec MsgSetId) : Prop :=
  ∀ m1 m2, Val.mem m1 (s.msgs src.msid) → Val.mem m2 (s.msgs src.msid) →
    getField m.sem.ops m1 src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom) →
    getField m.sem.ops m2 src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom) →
    getFields m.sem.ops m1 src.keyFields = getFields m.sem.ops m2 src.keyFields →
    getField m.sem.ops m1 src.valField = getField m.sem.ops m2 src.valField

def holdsOneShot (s : m.RState) (os : OneShotSpec MapId) (src : SourceSpec MsgSetId) : Prop :=
  ∀ k : MapKey sizes (m.ops.mapSchema os.mapId).keyGroups,
    m.entryVal (s.maps os.mapId k) os.guardField = Val.atom (m.sem.ops.atomVal os.freshAtom) →
    ∀ msg, Val.mem msg (s.msgs src.msid) →
      getField m.sem.ops msg src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom) →
      getFields m.sem.ops msg src.keyFields ≠ os.keyMatch.map (m.evalKeySlot (mapKeyToVals k))

def holdsProvMap (s : m.RState) (pm : ProvMapSpec MapId) (src : SourceSpec MsgSetId) : Prop :=
  (∀ k, hasRecordFields m.sem.ops (s.maps pm.mapId k) pm.recordFields) ∧
  (∀ k, getField m.sem.ops (s.maps pm.mapId k) pm.activeField ≠ Val.atom (m.sem.ops.atomVal pm.sentinelAtom) →
    ∃ msg, Val.mem msg (s.msgs src.msid) ∧
      getField m.sem.ops msg src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom) ∧
      getFields m.sem.ops msg src.keyFields =
        pm.keyBindings.map (m.evalMapKeyBinding (mapKeyToVals k) (s.maps pm.mapId k)) ∧
      getField m.sem.ops msg src.valField = getField m.sem.ops (s.maps pm.mapId k) pm.valField)

def holdsDerived (s : m.RState) (dr : DerivedSpec MsgSetId) (src : SourceSpec MsgSetId) : Prop :=
  ∀ msg, Val.mem msg (s.msgs dr.msid) →
    getField m.sem.ops msg dr.tagField = Val.atom (m.sem.ops.atomVal dr.tagAtom) →
    m.isActiveEntry msg dr.activeField dr.sentinelAtom →
    ∃ w, Val.mem w (s.msgs src.msid) ∧
      getField m.sem.ops w src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom) ∧
      getFields m.sem.ops w src.keyFields = getFields m.sem.ops msg dr.keyFields ∧
      getField m.sem.ops w src.valField = getField m.sem.ops msg dr.valField

def valid (s : m.RState) : Prop :=
  (∀ msid, Val.isSet (s.msgs msid)) ∧
  (∀ src ∈ m.ops.inv.sources, m.holdsSource s src) ∧
  (∀ os ∈ m.ops.inv.oneShots, ∀ src, m.ops.inv.sources[os.sourceIdx]? = some src → m.holdsOneShot s os src) ∧
  (∀ pm ∈ m.ops.inv.provMaps, ∀ src, m.ops.inv.sources[pm.sourceIdx]? = some src → m.holdsProvMap s pm src) ∧
  (∀ dr ∈ m.ops.inv.derived, ∀ src, m.ops.inv.sources[dr.sourceIdx]? = some src → m.holdsDerived s dr src)

theorem holdsDerived_uniformVal {s : m.RState} {dr : DerivedSpec MsgSetId} {src : SourceSpec MsgSetId}
    (hs : m.holdsSource s src) (hd : m.holdsDerived s dr src)
    {m1 m2 : Val sizes A}
    (hm1 : Val.mem m1 (s.msgs dr.msid)) (hm2 : Val.mem m2 (s.msgs dr.msid))
    (ht1 : getField m.sem.ops m1 dr.tagField = Val.atom (m.sem.ops.atomVal dr.tagAtom))
    (ht2 : getField m.sem.ops m2 dr.tagField = Val.atom (m.sem.ops.atomVal dr.tagAtom))
    (ha1 : m.isActiveEntry m1 dr.activeField dr.sentinelAtom)
    (ha2 : m.isActiveEntry m2 dr.activeField dr.sentinelAtom)
    (hk : getFields m.sem.ops m1 dr.keyFields = getFields m.sem.ops m2 dr.keyFields) :
    getField m.sem.ops m1 dr.valField = getField m.sem.ops m2 dr.valField := by
  rcases hd m1 hm1 ht1 ha1 with ⟨w1, hw1, hwt1, hwk1, hwv1⟩
  rcases hd m2 hm2 ht2 ha2 with ⟨w2, hw2, hwt2, hwk2, hwv2⟩
  have hweq := hs w1 w2 hw1 hw2 hwt1 hwt2 (hwk1.trans (hk.trans hwk2.symm))
  rw [← hwv1, ← hwv2, hweq]

private theorem evalKeySlot_rename (p : GroupPerm sizes) (ks : List (Val sizes A)) (s : KeySlotSpec) :
    m.evalKeySlot (ks.map (renameVal p)) s = renameVal p (m.evalKeySlot ks s) := by
  cases s with
  | mapKey i =>
    simp only [evalKeySlot, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ks[i]? <;> rfl
  | constAtom a => rfl

private theorem evalMapKeyBinding_rename (p : GroupPerm sizes) (ks : List (Val sizes A))
    (entry : Val sizes A) (b : MapKeyBinding) :
    m.evalMapKeyBinding (ks.map (renameVal p)) (renameVal p entry) b =
      renameVal p (m.evalMapKeyBinding ks entry b) := by
  cases b with
  | mapKey i =>
    simp only [evalMapKeyBinding, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ks[i]? <;> rfl
  | entryField f => exact getField_rename p m.sem.ops entry f

private theorem entryVal_rename (p : GroupPerm sizes) (v : Val sizes A) (f : Option Nat) :
    m.entryVal (renameVal p v) f = renameVal p (m.entryVal v f) := by
  cases f with
  | none => rfl
  | some fid => exact getField_rename p m.sem.ops v fid

private theorem isActiveEntry_rename (p : GroupPerm sizes) (v : Val sizes A) (af sa : Option Nat) :
    m.isActiveEntry (renameVal p v) af sa ↔ m.isActiveEntry v af sa := by
  unfold isActiveEntry
  cases af with
  | none => exact Iff.rfl
  | some f =>
    cases sa with
    | none => exact Iff.rfl
    | some a =>
      dsimp only
      rw [getField_rename]
      constructor
      · intro h he; apply h; rw [he]; rfl
      · intro h he; apply h; exact (renameVal_injective p).mp he

private theorem list_map_renameVal_inj (p : GroupPerm sizes) :
    ∀ {xs ys : List (Val sizes A)}, xs.map (renameVal p) = ys.map (renameVal p) → xs = ys
  | [], [], _ => rfl
  | a :: xs, b :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact congr (congrArg List.cons ((renameVal_injective p).mp h.1)) (list_map_renameVal_inj p h.2)

theorem valid_rename (p : GroupPerm sizes) (s : m.RState) (hv : m.valid s) :
    m.valid (m.renameFD p s) := by
  rcases hv with ⟨hset, hsrc, hos, hpm, hdr⟩
  refine ⟨fun msid => (Val.isSet_rename p _).mpr (hset msid), ?_, ?_, ?_, ?_⟩
  · intro src hsrc_mem m1 m2 hm1 hm2 ht1 ht2 hkeq
    let a1 := renameVal p.inverse m1
    let a2 := renameVal p.inverse m2
    have ha1 : Val.mem a1 (s.msgs src.msid) := by
      have := (Val.mem_rename p a1 (s.msgs src.msid)).mp; rw [renameVal_right] at this; exact this hm1
    have ha2 : Val.mem a2 (s.msgs src.msid) := by
      have := (Val.mem_rename p a2 (s.msgs src.msid)).mp; rw [renameVal_right] at this; exact this hm2
    have hta1 : getField m.sem.ops a1 src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom) := by
      apply (renameVal_injective p).mp
      rw [← getField_rename, renameVal_right]; exact ht1
    have hta2 : getField m.sem.ops a2 src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom) := by
      apply (renameVal_injective p).mp
      rw [← getField_rename, renameVal_right]; exact ht2
    have hka : getFields m.sem.ops a1 src.keyFields = getFields m.sem.ops a2 src.keyFields := by
      apply list_map_renameVal_inj p
      rw [← getFields_rename, ← getFields_rename, renameVal_right, renameVal_right]; exact hkeq
    have hve := hsrc src hsrc_mem a1 a2 ha1 ha2 hta1 hta2 hka
    have := congrArg (renameVal p) hve
    rwa [← getField_rename, ← getField_rename, renameVal_right, renameVal_right] at this
  · intro os hos_mem src hsrc_at k hfresh msg hm htag hkeq
    have hfresh0 : m.entryVal (s.maps os.mapId (renameMapKey p.inverse k)) os.guardField =
        Val.atom (m.sem.ops.atomVal os.freshAtom) := by
      apply (renameVal_injective p).mp
      rw [← m.entryVal_rename]; exact hfresh
    let msg0 := renameVal p.inverse msg
    have hm0 : Val.mem msg0 (s.msgs src.msid) := by
      have := (Val.mem_rename p msg0 (s.msgs src.msid)).mp; rw [renameVal_right] at this; exact this hm
    have ht0 : getField m.sem.ops msg0 src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom) := by
      apply (renameVal_injective p).mp
      rw [← getField_rename, renameVal_right]; exact htag
    have hk0 : getFields m.sem.ops msg0 src.keyFields =
        os.keyMatch.map (m.evalKeySlot (mapKeyToVals (renameMapKey p.inverse k))) := by
      apply list_map_renameVal_inj p
      rw [← getFields_rename, renameVal_right, hkeq, List.map_map]
      apply List.map_congr_left
      intro ks _
      dsimp only [Function.comp_def]
      rw [← m.evalKeySlot_rename, ← mapKeyToVals_rename, renameMapKey_right]
    exact hos os hos_mem src hsrc_at (renameMapKey p.inverse k) hfresh0 msg0 hm0 ht0 hk0
  · intro pm hpm_mem src hsrc_at
    rcases hpm pm hpm_mem src hsrc_at with ⟨hrf, hwit⟩
    refine ⟨fun k => (hasRecordFields_rename p m.sem.ops _ _).mpr (hrf (renameMapKey p.inverse k)), ?_⟩
    intro k hact
    have hact0 : getField m.sem.ops (s.maps pm.mapId (renameMapKey p.inverse k)) pm.activeField ≠
        Val.atom (m.sem.ops.atomVal pm.sentinelAtom) := by
      intro he; apply hact
      change getField m.sem.ops (renameVal p _) _ = _
      rw [getField_rename, he]; rfl
    rcases hwit (renameMapKey p.inverse k) hact0 with ⟨w, hw, hwt, hwk, hwv⟩
    refine ⟨renameVal p w, (Val.mem_rename p w _).mpr hw, ?_, ?_, ?_⟩
    · rw [getField_rename, hwt]; rfl
    · rw [getFields_rename, hwk, List.map_map]
      apply List.map_congr_left
      intro b _
      change renameVal p (m.evalMapKeyBinding _ _ b) = m.evalMapKeyBinding (mapKeyToVals k) (renameVal p _) b
      rw [← m.evalMapKeyBinding_rename, ← mapKeyToVals_rename, renameMapKey_right]
    · change getField m.sem.ops (renameVal p w) src.valField = getField m.sem.ops (renameVal p _) pm.valField
      rw [getField_rename, getField_rename, hwv]
  · intro dr hdr_mem src hsrc_at msg hm htag hact
    let msg0 := renameVal p.inverse msg
    have hm0 : Val.mem msg0 (s.msgs dr.msid) := by
      have := (Val.mem_rename p msg0 (s.msgs dr.msid)).mp; rw [renameVal_right] at this; exact this hm
    have ht0 : getField m.sem.ops msg0 dr.tagField = Val.atom (m.sem.ops.atomVal dr.tagAtom) := by
      apply (renameVal_injective p).mp
      rw [← getField_rename, renameVal_right]; exact htag
    have ha0 : m.isActiveEntry msg0 dr.activeField dr.sentinelAtom := by
      have := (m.isActiveEntry_rename p msg0 dr.activeField dr.sentinelAtom).mp
      rw [renameVal_right] at this; exact this hact
    rcases hdr dr hdr_mem src hsrc_at msg0 hm0 ht0 ha0 with ⟨w, hw, hwt, hwk, hwv⟩
    refine ⟨renameVal p w, (Val.mem_rename p w _).mpr hw, ?_, ?_, ?_⟩
    · rw [getField_rename, hwt]; rfl
    · rw [getFields_rename, hwk, ← getFields_rename, renameVal_right]
    · rw [getField_rename, hwv, ← getField_rename, renameVal_right]

/-! ### Section 10: Concrete Semantics & Equivariance of ChooseSite and StepItems -/

def sitePred (s : m.RState) (env : Env sizes A) (site : KeyedChooseSite d FullVar MsgSetId)
    (msg : Val sizes A) : Prop :=
  getField m.sem.ops msg site.tagField = Val.atom (m.sem.ops.atomVal site.tagAtom) ∧
  getFields m.sem.ops msg site.keyFields = site.keyExprs.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) ∧
  (match site.activeFieldNeq with
   | some (af, sa) => getField m.sem.ops msg af ≠ Val.atom (m.sem.ops.atomVal sa)
   | none => True) ∧
  evalForm m.sem.ops (m.toEquivState s) (m.toEquivState s) (push env msg) site.extraPred

theorem sitePred_rename (p : GroupPerm sizes) (s : m.RState) (env : Env sizes A)
    (site : KeyedChooseSite d FullVar MsgSetId) (msg : Val sizes A) :
    m.sitePred (m.renameFD p s) (renameEnv p env) site (renameVal p msg) ↔ m.sitePred s env site msg := by
  unfold sitePred
  rw [m.toEquivState_rename]
  apply and_congr
  · rw [getField_rename]
    constructor
    · intro h; exact (renameVal_injective p).mp h
    · intro h; rw [h]; rfl
  apply and_congr
  · rw [getFields_rename]
    have hmap : site.keyExprs.map (evalExpr m.sem.ops (renameState p (m.toEquivState s))
          (renameState p (m.toEquivState s)) (renameEnv p env)) =
        (site.keyExprs.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)).map (renameVal p) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro e _
      exact evalExpr_equivariant p m.sem.ops (m.toEquivState s) (m.toEquivState s) env e
    rw [hmap]
    constructor
    · exact list_map_renameVal_inj p
    · intro h; rw [h]
  apply and_congr
  · cases site.activeFieldNeq with
    | none => exact Iff.rfl
    | some paf =>
      rcases paf with ⟨af, sa⟩
      dsimp only
      rw [getField_rename]
      constructor
      · intro h he; apply h; rw [he]; rfl
      · intro h he; apply h; exact (renameVal_injective p).mp he
  · rw [← renameEnv_push]
    exact evalForm_equivariant p m.sem.ops (m.toEquivState s) (m.toEquivState s) (push env msg) site.extraPred

def evalChooseSite (s : m.RState) (env : Env sizes A)
    (site : KeyedChooseSite d FullVar MsgSetId) : Option (Val sizes A) :=
  match site.condExpr with
  | some (ce, sa) =>
    @ite _ (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env ce = Val.atom (m.sem.ops.atomVal sa))
      (Classical.propDecidable _)
      (some (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env site.fallbackExpr))
      (chooseKeyedProj m.sem.valRank (s.msgs site.msid) (m.sitePred s env site) (m.sem.ops.atomVal site.projField))
  | none =>
    chooseKeyedProj m.sem.valRank (s.msgs site.msid) (m.sitePred s env site) (m.sem.ops.atomVal site.projField)

def factsHold (s : m.RState) (env : Env sizes A) (facts : StepFacts d FullVar MapId MsgSetId) : Prop :=
  (∀ bd msid, (bd, msid) ∈ facts.msgLocals → bd < facts.depth ∧ Val.mem (env (facts.depth - 1 - bd)) (s.msgs msid)) ∧
  (∀ bd tf ta, (bd, tf, ta) ∈ facts.msgTags →
    bd < facts.depth ∧ getField m.sem.ops (env (facts.depth - 1 - bd)) tf = Val.atom (m.sem.ops.atomVal ta)) ∧
  (∀ atD msid tf ta kfs kes, (atD, msid, tf, ta, kfs, kes) ∈ facts.keyAbsents →
    atD ≤ facts.depth ∧
    (kes.all isSimple = true →
      ∀ msg, Val.mem msg (s.msgs msid) →
        getField m.sem.ops msg tf = Val.atom (m.sem.ops.atomVal ta) →
        getFields m.sem.ops msg kfs ≠
          (kes.map (shiftSimple (facts.depth - atD))).map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env))) ∧
  (∀ atD osIdx kes, (atD, osIdx, kes) ∈ facts.oneShots →
    atD ≤ facts.depth ∧
    (kes.all isSimple = true →
      ∀ os, m.ops.inv.oneShots[osIdx]? = some os →
        ∃ k : MapKey sizes (m.ops.mapSchema os.mapId).keyGroups,
          mapKeyToVals k = (kes.map (shiftSimple (facts.depth - atD))).map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) ∧
          m.entryVal (s.maps os.mapId k) os.guardField = Val.atom (m.sem.ops.atomVal os.freshAtom))) ∧
  (∀ atD fe fa, (atD, fe, fa) ∈ facts.neqAtoms →
    atD ≤ facts.depth ∧
    (isSimple fe = true →
      evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env (shiftSimple (facts.depth - atD) fe) ≠
        Val.atom (m.sem.ops.atomVal fa))) ∧
  (∀ atD mid kes, (atD, mid, kes) ∈ facts.inMapDoms →
    atD ≤ facts.depth ∧
    (kes.all isSimple = true →
      ∃ k : MapKey sizes (m.ops.mapSchema mid).keyGroups,
        mapKeyToVals k = (kes.map (shiftSimple (facts.depth - atD))).map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)))

private theorem factsHold_empty (s : m.RState) (env : Env sizes A) : m.factsHold s env {} :=
  ⟨fun _ _ h => False.elim (List.not_mem_nil h),
   fun _ _ _ h => False.elim (List.not_mem_nil h),
   fun _ _ _ _ _ _ h => False.elim (List.not_mem_nil h),
   fun _ _ _ h => False.elim (List.not_mem_nil h),
   fun _ _ _ h => False.elim (List.not_mem_nil h),
   fun _ _ _ h => False.elim (List.not_mem_nil h)⟩

private theorem shiftSimple_zero {d : Nat} {V : Type} :
    ∀ {e : Expr d V}, isSimple e = true → shiftSimple 0 e = e
  | .atom _, _ => rfl
  | .var _, _ => rfl
  | .localVar _, _ => rfl
  | .fnApp f a, h => by
    simp only [isSimple, Bool.and_eq_true] at h
    simp only [shiftSimple, shiftSimple_zero h.1, shiftSimple_zero h.2]

private theorem shiftSimple_succ {d : Nat} {V : Type} (k : Nat) :
    ∀ {e : Expr d V}, isSimple e = true → shiftSimple (k + 1) e = shiftSimple 1 (shiftSimple k e)
  | .atom _, _ => rfl
  | .var _, _ => rfl
  | .localVar i, _ => by simp only [shiftSimple]; exact congrArg Expr.localVar (by omega)
  | .fnApp f a, h => by
    simp only [isSimple, Bool.and_eq_true] at h
    simp only [shiftSimple, shiftSimple_succ k h.1, shiftSimple_succ k h.2]

private theorem isSimple_shiftSimple {d : Nat} {V : Type} (k : Nat) :
    ∀ {e : Expr d V}, isSimple e = true → isSimple (shiftSimple k e) = true
  | .atom _, _ => rfl
  | .var _, _ => rfl
  | .localVar _, _ => rfl
  | .fnApp f a, h => by
    simp only [isSimple, Bool.and_eq_true] at h
    simp only [shiftSimple, isSimple, isSimple_shiftSimple k h.1, isSimple_shiftSimple k h.2, Bool.and_self]

private theorem factsHold_push {s : m.RState} {env : Env sizes A} {facts : StepFacts d FullVar MapId MsgSetId}
    (hf : m.factsHold s env facts) (w : Val sizes A) :
    m.factsHold s (push env w) { facts with depth := facts.depth + 1 } := by
  rcases hf with ⟨hml, hmt, hka, hos, hna, hdom⟩
  have hshift : ∀ (atD : Nat) (e : Expr d FullVar), atD ≤ facts.depth → isSimple e = true →
      evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) (push env w) (shiftSimple (facts.depth + 1 - atD) e) =
      evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env (shiftSimple (facts.depth - atD) e) := by
    intro atD e hle hs
    have hsub : facts.depth + 1 - atD = (facts.depth - atD) + 1 := by omega
    rw [hsub, shiftSimple_succ (facts.depth - atD) hs]
    exact evalExpr_shiftSimple m.sem.ops (m.toEquivState s) (m.toEquivState s) env (push env w) 1
      (fun _ => rfl) (shiftSimple (facts.depth - atD) e) (isSimple_shiftSimple _ hs)
  have hshiftList : ∀ (atD : Nat) (kes : List (Expr d FullVar)), atD ≤ facts.depth → kes.all isSimple = true →
      (kes.map (shiftSimple (facts.depth + 1 - atD))).map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) (push env w)) =
      (kes.map (shiftSimple (facts.depth - atD))).map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) := by
    intro atD kes hle hall
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro e he
    exact hshift atD e hle (List.all_eq_true.mp hall e he)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro bd msid hm
    rcases hml bd msid hm with ⟨hlt, hmem⟩
    dsimp only
    have hidx : facts.depth + 1 - 1 - bd = (facts.depth - 1 - bd) + 1 := by omega
    refine ⟨by omega, ?_⟩
    rw [hidx]; exact hmem
  · intro bd tf ta hm
    rcases hmt bd tf ta hm with ⟨hlt, htag⟩
    dsimp only
    have hidx : facts.depth + 1 - 1 - bd = (facts.depth - 1 - bd) + 1 := by omega
    refine ⟨by omega, ?_⟩
    rw [hidx]; exact htag
  · intro atD msid tf ta kfs kes hm
    rcases hka atD msid tf ta kfs kes hm with ⟨hle, hbody⟩
    dsimp only
    refine ⟨by omega, fun hall => ?_⟩
    rw [hshiftList atD kes hle hall]
    exact hbody hall
  · intro atD osIdx kes hm
    rcases hos atD osIdx kes hm with ⟨hle, hbody⟩
    dsimp only
    refine ⟨by omega, fun hall => ?_⟩
    rw [hshiftList atD kes hle hall]
    exact hbody hall
  · intro atD fe fa hm
    rcases hna atD fe fa hm with ⟨hle, hbody⟩
    dsimp only
    refine ⟨by omega, fun hs => ?_⟩
    rw [hshift atD fe hle hs]
    exact hbody hs
  · intro atD mid kes hm
    rcases hdom atD mid kes hm with ⟨hle, hbody⟩
    dsimp only
    refine ⟨by omega, fun hall => ?_⟩
    rw [hshiftList atD kes hle hall]
    exact hbody hall

private theorem zip_mem_eq_of_map_eq {α β : Type} :
    ∀ {xs : List α} {ys : List β} {f : α → Val sizes A} {g : β → Val sizes A},
      xs.map f = ys.map g → ∀ {x y}, (x, y) ∈ xs.zip ys → f x = g y
  | [], _, _, _, _, _, _, hm => by simp at hm
  | _, [], _, _, _, _, _, hm => by simp at hm
  | a :: xs, b :: ys, f, g, hmap, x, y, hm => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    simp only [List.zip_cons_cons, List.mem_cons] at hm
    rcases hm with heq | htail
    · injection heq with hx hy; subst hx; subst hy; exact hmap.1
    · exact zip_mem_eq_of_map_eq hmap.2 htail

theorem evalChooseSite_equivariant (p : GroupPerm sizes) (s : m.RState) (env : Env sizes A)
    (facts : StepFacts d FullVar MapId MsgSetId) (site : KeyedChooseSite d FullVar MsgSetId)
    (hv : m.valid s) (hf : m.factsHold s env facts)
    (hvalid : checkChooseSiteValid m.ops.inv facts site = true) :
    m.evalChooseSite (m.renameFD p s) (renameEnv p env) site =
      (m.evalChooseSite s env site).map (renameVal p) := by
  have hwf := m.opsValid
  simp only [checkOpsValid, checkInvWellFormed, Bool.and_eq_true] at hwf
  have hagree : ∀ (hcond : ∀ ce sa, site.condExpr = some (ce, sa) →
        evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env ce ≠ Val.atom (m.sem.ops.atomVal sa)),
      ∀ m1 m2, Val.mem m1 (s.msgs site.msid) → m.sitePred s env site m1 →
        Val.mem m2 (s.msgs site.msid) → m.sitePred s env site m2 →
        Val.apply m1 (Val.atom (m.sem.ops.atomVal site.projField)) =
          Val.apply m2 (Val.atom (m.sem.ops.atomVal site.projField)) := by
    intro hcond m1 m2 hm1 hp1 hm2 hp2
    unfold checkChooseSiteValid at hvalid
    cases hj : site.just with
    | source srcIdx =>
      rw [hj] at hvalid; dsimp only at hvalid
      cases hsrc_at : m.ops.inv.sources[srcIdx]? with
      | none => rw [hsrc_at] at hvalid; cases hvalid
      | some src =>
        rw [hsrc_at] at hvalid; dsimp only at hvalid
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
        rcases hvalid with ⟨⟨⟨⟨⟨hmsid, htf⟩, hta⟩, hkfs⟩, hpf⟩, _⟩
        have hsrc_mem : src ∈ m.ops.inv.sources := List.mem_of_getElem? hsrc_at
        have hs := hv.2.1 src hsrc_mem
        unfold sitePred at hp1 hp2
        rw [hmsid] at hm1 hm2
        rw [htf, hta, hkfs] at hp1 hp2
        rw [hpf]
        exact hs m1 m2 hm1 hm2 hp1.1 hp2.1 (hp1.2.1.trans hp2.2.1.symm)
    | derived drIdx =>
      rw [hj] at hvalid; dsimp only at hvalid
      cases hdr_at : m.ops.inv.derived[drIdx]? with
      | none => rw [hdr_at] at hvalid; cases hvalid
      | some dr =>
        rw [hdr_at] at hvalid; dsimp only at hvalid
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
        rcases hvalid with ⟨⟨⟨⟨⟨⟨hmsid, htf⟩, hta⟩, hkfs⟩, hpf⟩, _⟩, hactOk⟩
        have hdr_mem : dr ∈ m.ops.inv.derived := List.mem_of_getElem? hdr_at
        have hlt : dr.sourceIdx < m.ops.inv.sources.length :=
          of_decide_eq_true (List.all_eq_true.mp hwf.1.1.1.1.1.2.2 dr hdr_mem)
        have hsrc_at : m.ops.inv.sources[dr.sourceIdx]? = some (m.ops.inv.sources[dr.sourceIdx]'hlt) :=
          List.getElem?_eq_getElem hlt
        have hsrc_mem : m.ops.inv.sources[dr.sourceIdx]'hlt ∈ m.ops.inv.sources := List.getElem_mem hlt
        have hs := hv.2.1 _ hsrc_mem
        have hd := hv.2.2.2.2 dr hdr_mem _ hsrc_at
        have hact_of : ∀ msg, m.sitePred s env site msg → m.isActiveEntry msg dr.activeField dr.sentinelAtom := by
          intro msg hpm
          unfold isActiveEntry
          cases haf : dr.activeField with
          | none => trivial
          | some af =>
            cases hsa : dr.sentinelAtom with
            | none => trivial
            | some sa =>
              rw [haf, hsa] at hactOk
              simp only [Bool.or_eq_true] at hactOk
              rcases hactOk with (hbyPred | hbyCond) | hbyFact
              · cases hafn : site.activeFieldNeq with
                | none => rw [hafn] at hbyPred; cases hbyPred
                | some paf =>
                  rw [hafn] at hbyPred
                  simp only [Bool.and_eq_true, beq_iff_eq] at hbyPred
                  rcases paf with ⟨af', sa'⟩
                  rcases hbyPred with ⟨rfl, rfl⟩
                  have hne := hpm.2.2.1
                  rw [hafn] at hne
                  exact hne
              · cases hce : site.condExpr with
                | none => rw [hce] at hbyCond; cases hbyCond
                | some pce =>
                  rcases pce with ⟨condE, condSa⟩
                  rw [hce] at hbyCond
                  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hbyCond
                  rcases hbyCond with ⟨rfl, ⟨⟨kf, ke⟩, hzip, hkf, heq⟩⟩
                  have heq' : condE = ke := exprEqSimple_sound heq
                  subst hkf; subst heq'
                  have hget := zip_mem_eq_of_map_eq (f := getField m.sem.ops msg)
                    (g := evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) hpm.2.1 hzip
                  dsimp only
                  rw [hget]
                  exact hcond condE condSa hce
              · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hbyFact
                rcases hbyFact with ⟨⟨atD, fe, fsa⟩, hmem_na, ⟨rfl, hsimp⟩, ⟨⟨kf, ke⟩, hzip, hkf, heq⟩⟩
                have heq' : shiftSimple (facts.depth - atD) fe = ke := exprEqSimple_sound heq
                subst hkf; subst heq'
                have hget := zip_mem_eq_of_map_eq (f := getField m.sem.ops msg)
                  (g := evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) hpm.2.1 hzip
                dsimp only
                rw [hget]
                exact (hf.2.2.2.2.1 atD fe fsa hmem_na).2 hsimp
        have ha1 := hact_of m1 hp1
        have ha2 := hact_of m2 hp2
        unfold sitePred at hp1 hp2
        rw [hmsid] at hm1 hm2
        rw [htf, hta, hkfs] at hp1 hp2
        rw [hpf]
        exact m.holdsDerived_uniformVal hs hd hm1 hm2 hp1.1 hp2.1 ha1 ha2 (hp1.2.1.trans hp2.2.1.symm)
  unfold evalChooseSite
  cases hce : site.condExpr with
  | none =>
    change chooseKeyedProj m.sem.valRank (renameVal p (s.msgs site.msid))
        (m.sitePred (m.renameFD p s) (renameEnv p env) site) (m.sem.ops.atomVal site.projField) = _
    exact chooseKeyedProj_equivariant p m.sem.valRank (s.msgs site.msid)
      (m.sitePred s env site) (m.sitePred (m.renameFD p s) (renameEnv p env) site)
      (m.sem.ops.atomVal site.projField)
      (fun msg => m.sitePred_rename p s env site msg)
      (hagree (fun _ _ hc => by rw [hce] at hc; cases hc))
  | some pce =>
    rcases pce with ⟨ce, sa⟩
    dsimp only
    rw [m.toEquivState_rename, evalExpr_equivariant, evalExpr_equivariant]
    have hiff : renameVal p (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env ce) =
        Val.atom (m.sem.ops.atomVal sa) ↔
        evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env ce = Val.atom (m.sem.ops.atomVal sa) := by
      constructor
      · intro h; exact (renameVal_injective p).mp h
      · intro h; rw [h]; rfl
    by_cases hc : evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env ce = Val.atom (m.sem.ops.atomVal sa)
    · have hc' := hiff.mpr hc
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc'), ite_eq_left_of_eq_true _ _ (eq_true hc)]; rfl
    · have hc' : ¬ (renameVal p (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env ce) =
          Val.atom (m.sem.ops.atomVal sa)) := fun h => hc (hiff.mp h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc'), ite_eq_right_of_eq_false _ _ (eq_false hc)]
      change chooseKeyedProj m.sem.valRank (renameVal p (s.msgs site.msid))
          (m.sitePred (m.renameFD p s) (renameEnv p env) site) (m.sem.ops.atomVal site.projField) = _
      exact chooseKeyedProj_equivariant p m.sem.valRank (s.msgs site.msid)
        (m.sitePred s env site) (m.sitePred (m.renameFD p s) (renameEnv p env) site)
        (m.sem.ops.atomVal site.projField)
        (fun msg => m.sitePred_rename p s env site msg)
        (hagree (fun ce' sa' h => by rw [hce] at h; injection h with heq; injection heq with h1 h2; subst h1; subst h2; exact hc))

-- Evaluate a list of StepItems producing either a witness-bound final env (`evalStepItems`)
-- or an empty-witness CHOOSE error (`stepItemsError`).
def evalStepItems (s : m.RState) :
    Env sizes A → List (StepItem d FullVar MapId MsgSetId) → Env sizes A → Prop
  | env, [], envOut => envOut = env
  | env, item :: rest, envOut =>
    let sE := m.toEquivState s
    match item with
    | .bindSet sp => ∃ w, evalSetPred m.sem.ops sE sE env sp w ∧ evalStepItems s (push env w) rest envOut
    | .bindMsg msid => ∃ w, Val.mem w (s.msgs msid) ∧ evalStepItems s (push env w) rest envOut
    | .letExpr e => evalStepItems s (push env (evalExpr m.sem.ops sE sE env e)) rest envOut
    | .guard f => evalForm m.sem.ops sE sE env f ∧ evalStepItems s env rest envOut
    | .guardKeyAbsent msid tf ta kfs kes =>
      (∀ msg, Val.mem msg (s.msgs msid) →
        getField m.sem.ops msg tf = Val.atom (m.sem.ops.atomVal ta) →
        getFields m.sem.ops msg kfs ≠ kes.map (evalExpr m.sem.ops sE sE env)) ∧
      evalStepItems s env rest envOut
    | .guardMsgTag lidx tf ta =>
      getField m.sem.ops (env lidx) tf = Val.atom (m.sem.ops.atomVal ta) ∧
      evalStepItems s env rest envOut
    | .guardOneShot osIdx kes =>
      (∀ os, m.ops.inv.oneShots[osIdx]? = some os →
        ∃ k : MapKey sizes (m.ops.mapSchema os.mapId).keyGroups,
          mapKeyToVals k = kes.map (evalExpr m.sem.ops sE sE env) ∧
          m.entryVal (s.maps os.mapId k) os.guardField = Val.atom (m.sem.ops.atomVal os.freshAtom)) ∧
      evalStepItems s env rest envOut
    | .guardNeqAtom e a =>
      evalExpr m.sem.ops sE sE env e ≠ Val.atom (m.sem.ops.atomVal a) ∧
      evalStepItems s env rest envOut
    | .guardInMapDom mid kes =>
      (∃ k : MapKey sizes (m.ops.mapSchema mid).keyGroups,
        mapKeyToVals k = kes.map (evalExpr m.sem.ops sE sE env)) ∧
      evalStepItems s env rest envOut
    | .choose site =>
      match m.evalChooseSite s env site with
      | none => False
      | some v => evalStepItems s (push env v) rest envOut

def stepItemsError (s : m.RState) :
    Env sizes A → List (StepItem d FullVar MapId MsgSetId) → Prop
  | _, [] => False
  | env, item :: rest =>
    let sE := m.toEquivState s
    match item with
    | .bindSet sp => ∃ w, evalSetPred m.sem.ops sE sE env sp w ∧ stepItemsError s (push env w) rest
    | .bindMsg msid => ∃ w, Val.mem w (s.msgs msid) ∧ stepItemsError s (push env w) rest
    | .letExpr e => stepItemsError s (push env (evalExpr m.sem.ops sE sE env e)) rest
    | .guard f => evalForm m.sem.ops sE sE env f ∧ stepItemsError s env rest
    | .guardKeyAbsent msid tf ta kfs kes =>
      (∀ msg, Val.mem msg (s.msgs msid) →
        getField m.sem.ops msg tf = Val.atom (m.sem.ops.atomVal ta) →
        getFields m.sem.ops msg kfs ≠ kes.map (evalExpr m.sem.ops sE sE env)) ∧
      stepItemsError s env rest
    | .guardMsgTag lidx tf ta =>
      getField m.sem.ops (env lidx) tf = Val.atom (m.sem.ops.atomVal ta) ∧
      stepItemsError s env rest
    | .guardOneShot osIdx kes =>
      (∀ os, m.ops.inv.oneShots[osIdx]? = some os →
        ∃ k : MapKey sizes (m.ops.mapSchema os.mapId).keyGroups,
          mapKeyToVals k = kes.map (evalExpr m.sem.ops sE sE env) ∧
          m.entryVal (s.maps os.mapId k) os.guardField = Val.atom (m.sem.ops.atomVal os.freshAtom)) ∧
      stepItemsError s env rest
    | .guardNeqAtom e a =>
      evalExpr m.sem.ops sE sE env e ≠ Val.atom (m.sem.ops.atomVal a) ∧
      stepItemsError s env rest
    | .guardInMapDom mid kes =>
      (∃ k : MapKey sizes (m.ops.mapSchema mid).keyGroups,
        mapKeyToVals k = kes.map (evalExpr m.sem.ops sE sE env)) ∧
      stepItemsError s env rest
    | .choose site =>
      match m.evalChooseSite s env site with
      | none => True
      | some v => stepItemsError s (push env v) rest

private theorem map_shiftSimple_zero {d : Nat} {V : Type} :
    ∀ {kes : List (Expr d V)}, kes.all isSimple = true → kes.map (shiftSimple 0) = kes
  | [], _ => rfl
  | e :: rest, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [List.map_cons, shiftSimple_zero hall.1, map_shiftSimple_zero hall.2]

private theorem factsHold_bindMsg {s : m.RState} {env : Env sizes A}
    {fIn : StepFacts d FullVar MapId MsgSetId} {msid : MsgSetId} {w : Val sizes A}
    (hf : m.factsHold s env fIn) (hw : Val.mem w (s.msgs msid)) :
    m.factsHold s (push env w)
      { fIn with depth := fIn.depth + 1, msgLocals := (fIn.depth, msid) :: fIn.msgLocals } := by
  have hf' := m.factsHold_push hf w
  refine ⟨?_, hf'.2.1, hf'.2.2.1, hf'.2.2.2.1, hf'.2.2.2.2.1, hf'.2.2.2.2.2⟩
  intro bd mid hmem
  dsimp only at hmem ⊢
  rcases List.mem_cons.mp hmem with heq | htail
  · injection heq with hbd hmid; subst hbd; subst hmid
    refine ⟨by omega, ?_⟩
    have h0 : fIn.depth + 1 - 1 - fIn.depth = 0 := by omega
    rw [h0]; exact hw
  · exact hf'.1 bd mid htail

private theorem factsHold_guardKeyAbsent {s : m.RState} {env : Env sizes A}
    {fIn : StepFacts d FullVar MapId MsgSetId} {msid : MsgSetId} {tf ta : Nat}
    {kfs : List Nat} {kes : List (Expr d FullVar)}
    (hf : m.factsHold s env fIn)
    (h : ∀ msg, Val.mem msg (s.msgs msid) →
      getField m.sem.ops msg tf = Val.atom (m.sem.ops.atomVal ta) →
      getFields m.sem.ops msg kfs ≠ kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)) :
    m.factsHold s env { fIn with keyAbsents := (fIn.depth, msid, tf, ta, kfs, kes) :: fIn.keyAbsents } := by
  refine ⟨hf.1, hf.2.1, ?_, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  intro atD mid tf' ta' kfs' kes' hmem
  dsimp only at hmem ⊢
  rcases List.mem_cons.mp hmem with heq | htail
  · rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨Nat.le_refl _, fun hall => ?_⟩
    rw [Nat.sub_self, map_shiftSimple_zero hall]; exact h
  · exact hf.2.2.1 atD mid tf' ta' kfs' kes' htail

private theorem factsHold_guardMsgTag {s : m.RState} {env : Env sizes A}
    {fIn : StepFacts d FullVar MapId MsgSetId} {lidx tf ta : Nat}
    (hf : m.factsHold s env fIn) (hlt : lidx < fIn.depth)
    (h : getField m.sem.ops (env lidx) tf = Val.atom (m.sem.ops.atomVal ta)) :
    m.factsHold s env { fIn with msgTags := (fIn.depth - 1 - lidx, tf, ta) :: fIn.msgTags } := by
  refine ⟨hf.1, ?_, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  intro bd tf' ta' hmem
  dsimp only at hmem ⊢
  rcases List.mem_cons.mp hmem with heq | htail
  · rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨by omega, ?_⟩
    have hidx : fIn.depth - 1 - (fIn.depth - 1 - lidx) = lidx := by omega
    rw [hidx]; exact h
  · exact hf.2.1 bd tf' ta' htail

private theorem factsHold_guardOneShot {s : m.RState} {env : Env sizes A}
    {fIn : StepFacts d FullVar MapId MsgSetId} {osIdx : Nat} {kes : List (Expr d FullVar)}
    (hf : m.factsHold s env fIn)
    (h : ∀ os, m.ops.inv.oneShots[osIdx]? = some os →
      ∃ k : MapKey sizes (m.ops.mapSchema os.mapId).keyGroups,
        mapKeyToVals k = kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) ∧
        m.entryVal (s.maps os.mapId k) os.guardField = Val.atom (m.sem.ops.atomVal os.freshAtom)) :
    m.factsHold s env { fIn with oneShots := (fIn.depth, osIdx, kes) :: fIn.oneShots } := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  intro atD oi kes' hmem
  dsimp only at hmem ⊢
  rcases List.mem_cons.mp hmem with heq | htail
  · rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨Nat.le_refl _, fun hall => ?_⟩
    rw [Nat.sub_self, map_shiftSimple_zero hall]; exact h
  · exact hf.2.2.2.1 atD oi kes' htail

private theorem factsHold_guardNeqAtom {s : m.RState} {env : Env sizes A}
    {fIn : StepFacts d FullVar MapId MsgSetId} {e : Expr d FullVar} {a : Nat}
    (hf : m.factsHold s env fIn)
    (h : evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env e ≠ Val.atom (m.sem.ops.atomVal a)) :
    m.factsHold s env { fIn with neqAtoms := (fIn.depth, e, a) :: fIn.neqAtoms } := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_, hf.2.2.2.2.2⟩
  intro atD fe fa hmem
  dsimp only at hmem ⊢
  rcases List.mem_cons.mp hmem with heq | htail
  · rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨Nat.le_refl _, fun hs => ?_⟩
    rw [Nat.sub_self, shiftSimple_zero hs]; exact h
  · exact hf.2.2.2.2.1 atD fe fa htail

private theorem factsHold_guardInMapDom {s : m.RState} {env : Env sizes A}
    {fIn : StepFacts d FullVar MapId MsgSetId} {mid : MapId} {kes : List (Expr d FullVar)}
    (hf : m.factsHold s env fIn)
    (h : ∃ k : MapKey sizes (m.ops.mapSchema mid).keyGroups,
      mapKeyToVals k = kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)) :
    m.factsHold s env { fIn with inMapDoms := (fIn.depth, mid, kes) :: fIn.inMapDoms } := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, ?_⟩
  intro atD mid' kes' hmem
  dsimp only at hmem ⊢
  rcases List.mem_cons.mp hmem with heq | htail
  · rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨Nat.le_refl _, fun hall => ?_⟩
    rw [Nat.sub_self, map_shiftSimple_zero hall]; exact h
  · exact hf.2.2.2.2.2 atD mid' kes' htail

theorem evalStepItems_factsHold {s : m.RState} :
    ∀ {items : List (StepItem d FullVar MapId MsgSetId)} {env envOut : Env sizes A}
      {fIn fOut : StepFacts d FullVar MapId MsgSetId},
      m.factsHold s env fIn →
      checkStepItems m.ops.inv fIn items = some fOut →
      m.evalStepItems s env items envOut →
      m.factsHold s envOut fOut
  | [], env, envOut, fIn, fOut, hf, hc, hev => by
    simp only [checkStepItems, Option.some.injEq] at hc
    subst hc
    simp only [evalStepItems] at hev
    subst hev
    exact hf
  | item :: rest, env, envOut, fIn, fOut, hf, hc, hev => by
    cases item with
    | bindSet sp =>
      rcases hev with ⟨w, _, hrest⟩
      exact evalStepItems_factsHold (m.factsHold_push hf w) hc hrest
    | bindMsg msid =>
      rcases hev with ⟨w, hw, hrest⟩
      exact evalStepItems_factsHold (m.factsHold_bindMsg hf hw) hc hrest
    | letExpr e =>
      exact evalStepItems_factsHold (m.factsHold_push hf _) hc hev
    | guard f =>
      unfold checkStepItems at hc; dsimp only at hc
      exact evalStepItems_factsHold hf hc hev.2
    | guardKeyAbsent msid tf ta kfs kes =>
      exact evalStepItems_factsHold (m.factsHold_guardKeyAbsent hf hev.1) hc hev.2
    | guardMsgTag lidx tf ta =>
      unfold checkStepItems at hc
      dsimp only at hc
      split at hc
      · rename_i hlt
        exact evalStepItems_factsHold (m.factsHold_guardMsgTag hf hlt hev.1) hc hev.2
      · cases hc
    | guardOneShot osIdx kes =>
      exact evalStepItems_factsHold (m.factsHold_guardOneShot hf hev.1) hc hev.2
    | guardNeqAtom e a =>
      exact evalStepItems_factsHold (m.factsHold_guardNeqAtom hf hev.1) hc hev.2
    | guardInMapDom mid kes =>
      exact evalStepItems_factsHold (m.factsHold_guardInMapDom hf hev.1) hc hev.2
    | choose site =>
      unfold checkStepItems at hc
      dsimp only at hc
      split at hc
      · simp only [evalStepItems] at hev
        cases hcs : m.evalChooseSite s env site with
        | none => rw [hcs] at hev; exact False.elim hev
        | some v =>
          rw [hcs] at hev
          exact evalStepItems_factsHold (m.factsHold_push hf v) hc hev
      · cases hc

-- Helper: equivariance of guards inside StepItems.
private theorem guardKeyAbsent_rename (p : GroupPerm sizes) (s : m.RState) (env : Env sizes A)
    (msid : MsgSetId) (tf ta : Nat) (kfs : List Nat) (kes : List (Expr d FullVar)) :
    (∀ msg, Val.mem msg (renameVal p (s.msgs msid)) →
      getField m.sem.ops msg tf = Val.atom (m.sem.ops.atomVal ta) →
      getFields m.sem.ops msg kfs ≠
        kes.map (evalExpr m.sem.ops (m.toEquivState (m.renameFD p s)) (m.toEquivState (m.renameFD p s)) (renameEnv p env))) ↔
    (∀ msg, Val.mem msg (s.msgs msid) →
      getField m.sem.ops msg tf = Val.atom (m.sem.ops.atomVal ta) →
      getFields m.sem.ops msg kfs ≠
        kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)) := by
  have hmap : kes.map (evalExpr m.sem.ops (m.toEquivState (m.renameFD p s)) (m.toEquivState (m.renameFD p s)) (renameEnv p env)) =
      (kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)).map (renameVal p) := by
    rw [m.toEquivState_rename, List.map_map]
    exact List.map_congr_left (fun e _ => evalExpr_equivariant p m.sem.ops _ _ env e)
  rw [hmap]
  constructor
  · intro h msg hm ht hke
    apply h (renameVal p msg) ((Val.mem_rename p msg _).mpr hm)
    · rw [getField_rename, ht]; rfl
    · rw [getFields_rename, hke]
  · intro h msg hm ht hke
    let msg0 := renameVal p.inverse msg
    have hm0 : Val.mem msg0 (s.msgs msid) := by
      have := (Val.mem_rename p msg0 (s.msgs msid)).mp; rw [renameVal_right] at this; exact this hm
    have ht0 : getField m.sem.ops msg0 tf = Val.atom (m.sem.ops.atomVal ta) := by
      apply (renameVal_injective p).mp; rw [← getField_rename, renameVal_right]; exact ht
    have hk0 : getFields m.sem.ops msg0 kfs = kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) := by
      apply list_map_renameVal_inj p; rw [← getFields_rename, renameVal_right]; exact hke
    exact h msg0 hm0 ht0 hk0

private theorem guardInMapDom_rename (p : GroupPerm sizes) (s : m.RState) (env : Env sizes A)
    (mid : MapId) (kes : List (Expr d FullVar)) :
    (∃ k : MapKey sizes (m.ops.mapSchema mid).keyGroups,
      mapKeyToVals k =
        kes.map (evalExpr m.sem.ops (m.toEquivState (m.renameFD p s)) (m.toEquivState (m.renameFD p s)) (renameEnv p env))) ↔
    (∃ k : MapKey sizes (m.ops.mapSchema mid).keyGroups,
      mapKeyToVals k = kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)) := by
  have hmap : kes.map (evalExpr m.sem.ops (m.toEquivState (m.renameFD p s)) (m.toEquivState (m.renameFD p s)) (renameEnv p env)) =
      (kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)).map (renameVal p) := by
    rw [m.toEquivState_rename, List.map_map]
    exact List.map_congr_left (fun e _ => evalExpr_equivariant p m.sem.ops _ _ env e)
  rw [hmap]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨renameMapKey p.inverse k, ?_⟩
    apply list_map_renameVal_inj p
    rw [← mapKeyToVals_rename, renameMapKey_right, hk]
  · rintro ⟨k, hk⟩
    exact ⟨renameMapKey p k, (mapKeyToVals_rename p k).trans (congrArg (List.map (renameVal p)) hk)⟩

private theorem guardOneShot_rename (p : GroupPerm sizes) (s : m.RState) (env : Env sizes A)
    (osIdx : Nat) (kes : List (Expr d FullVar)) :
    (∀ os, m.ops.inv.oneShots[osIdx]? = some os →
      ∃ k : MapKey sizes (m.ops.mapSchema os.mapId).keyGroups,
        mapKeyToVals k =
          kes.map (evalExpr m.sem.ops (m.toEquivState (m.renameFD p s)) (m.toEquivState (m.renameFD p s)) (renameEnv p env)) ∧
        m.entryVal ((m.renameFD p s).maps os.mapId k) os.guardField = Val.atom (m.sem.ops.atomVal os.freshAtom)) ↔
    (∀ os, m.ops.inv.oneShots[osIdx]? = some os →
      ∃ k : MapKey sizes (m.ops.mapSchema os.mapId).keyGroups,
        mapKeyToVals k = kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) ∧
        m.entryVal (s.maps os.mapId k) os.guardField = Val.atom (m.sem.ops.atomVal os.freshAtom)) := by
  have hmap : kes.map (evalExpr m.sem.ops (m.toEquivState (m.renameFD p s)) (m.toEquivState (m.renameFD p s)) (renameEnv p env)) =
      (kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)).map (renameVal p) := by
    rw [m.toEquivState_rename, List.map_map]
    exact List.map_congr_left (fun e _ => evalExpr_equivariant p m.sem.ops _ _ env e)
  rw [hmap]
  constructor
  · intro h os hos
    rcases h os hos with ⟨k, hk, hfr⟩
    refine ⟨renameMapKey p.inverse k, ?_, ?_⟩
    · apply list_map_renameVal_inj p; rw [← mapKeyToVals_rename, renameMapKey_right, hk]
    · apply (renameVal_injective p).mp
      rw [← m.entryVal_rename]; exact hfr
  · intro h os hos
    rcases h os hos with ⟨k, hk, hfr⟩
    refine ⟨renameMapKey p k, (mapKeyToVals_rename p k).trans (congrArg (List.map (renameVal p)) hk), ?_⟩
    change m.entryVal (renameVal p (s.maps os.mapId (renameMapKey p.inverse (renameMapKey p k)))) os.guardField = _
    rw [renameMapKey_left, m.entryVal_rename, hfr]; rfl

theorem evalStepItems_rename_imp (p : GroupPerm sizes) (s : m.RState) (hv : m.valid s) :
    ∀ {items : List (StepItem d FullVar MapId MsgSetId)} {env envOut : Env sizes A}
      {fIn fOut : StepFacts d FullVar MapId MsgSetId},
      m.factsHold s env fIn →
      checkStepItems m.ops.inv fIn items = some fOut →
      m.evalStepItems s env items envOut →
      m.evalStepItems (m.renameFD p s) (renameEnv p env) items (renameEnv p envOut)
  | [], env, envOut, fIn, fOut, _, _, hev => by
    simp only [evalStepItems] at hev ⊢
    subst hev; rfl
  | item :: rest, env, envOut, fIn, fOut, hf, hc, hev => by
    cases item with
    | bindSet sp =>
      rcases hev with ⟨w, hw, hrest⟩
      refine ⟨renameVal p w, ?_, ?_⟩
      · rw [m.toEquivState_rename]
        exact (evalSetPred_equivariant p m.sem.ops _ _ env sp w).mpr hw
      · rw [← renameEnv_push]
        exact evalStepItems_rename_imp p s hv (m.factsHold_push hf w) hc hrest
    | bindMsg msid =>
      rcases hev with ⟨w, hw, hrest⟩
      refine ⟨renameVal p w, (Val.mem_rename p w _).mpr hw, ?_⟩
      rw [← renameEnv_push]
      exact evalStepItems_rename_imp p s hv (m.factsHold_bindMsg hf hw) hc hrest
    | letExpr e =>
      change m.evalStepItems (m.renameFD p s) (push (renameEnv p env)
        (evalExpr m.sem.ops (m.toEquivState (m.renameFD p s)) (m.toEquivState (m.renameFD p s)) (renameEnv p env) e))
        rest (renameEnv p envOut)
      rw [m.toEquivState_rename, evalExpr_equivariant, ← renameEnv_push]
      exact evalStepItems_rename_imp p s hv (m.factsHold_push hf _) hc hev
    | guard f =>
      refine ⟨?_, evalStepItems_rename_imp p s hv hf hc hev.2⟩
      rw [m.toEquivState_rename]
      exact (evalForm_equivariant p m.sem.ops _ _ env f).mpr hev.1
    | guardKeyAbsent msid tf ta kfs kes =>
      exact ⟨(m.guardKeyAbsent_rename p s env msid tf ta kfs kes).mpr hev.1,
             evalStepItems_rename_imp p s hv (m.factsHold_guardKeyAbsent hf hev.1) hc hev.2⟩
    | guardMsgTag lidx tf ta =>
      unfold checkStepItems at hc
      dsimp only at hc
      split at hc
      · rename_i hlt
        refine ⟨?_, evalStepItems_rename_imp p s hv (m.factsHold_guardMsgTag hf hlt hev.1) hc hev.2⟩
        change getField m.sem.ops (renameVal p (env lidx)) tf = Val.atom (m.sem.ops.atomVal ta)
        rw [getField_rename, hev.1]; rfl
      · cases hc
    | guardOneShot osIdx kes =>
      exact ⟨(m.guardOneShot_rename p s env osIdx kes).mpr hev.1,
             evalStepItems_rename_imp p s hv (m.factsHold_guardOneShot hf hev.1) hc hev.2⟩
    | guardNeqAtom e a =>
      refine ⟨?_, evalStepItems_rename_imp p s hv (m.factsHold_guardNeqAtom hf hev.1) hc hev.2⟩
      rw [m.toEquivState_rename, evalExpr_equivariant]
      intro h; exact hev.1 ((renameVal_injective p).mp h)
    | guardInMapDom mid kes =>
      exact ⟨(m.guardInMapDom_rename p s env mid kes).mpr hev.1,
             evalStepItems_rename_imp p s hv (m.factsHold_guardInMapDom hf hev.1) hc hev.2⟩
    | choose site =>
      unfold checkStepItems at hc
      dsimp only at hc
      split at hc
      · rename_i hsiteOk
        simp only [evalStepItems] at hev ⊢
        rw [m.evalChooseSite_equivariant p s env fIn site hv hf hsiteOk]
        cases hcs : m.evalChooseSite s env site with
        | none => rw [hcs] at hev; exact False.elim hev
        | some v =>
          rw [hcs] at hev
          simp only [Option.map_some]
          rw [← renameEnv_push]
          exact evalStepItems_rename_imp p s hv (m.factsHold_push hf v) hc hev
      · cases hc

theorem stepItemsError_rename_imp (p : GroupPerm sizes) (s : m.RState) (hv : m.valid s) :
    ∀ {items : List (StepItem d FullVar MapId MsgSetId)} {env : Env sizes A}
      {fIn fOut : StepFacts d FullVar MapId MsgSetId},
      m.factsHold s env fIn →
      checkStepItems m.ops.inv fIn items = some fOut →
      m.stepItemsError s env items →
      m.stepItemsError (m.renameFD p s) (renameEnv p env) items
  | [], _, _, _, _, _, herr => False.elim herr
  | item :: rest, env, fIn, fOut, hf, hc, herr => by
    cases item with
    | bindSet sp =>
      rcases herr with ⟨w, hw, hrest⟩
      refine ⟨renameVal p w, ?_, ?_⟩
      · rw [m.toEquivState_rename]
        exact (evalSetPred_equivariant p m.sem.ops _ _ env sp w).mpr hw
      · rw [← renameEnv_push]
        exact stepItemsError_rename_imp p s hv (m.factsHold_push hf w) hc hrest
    | bindMsg msid =>
      rcases herr with ⟨w, hw, hrest⟩
      refine ⟨renameVal p w, (Val.mem_rename p w _).mpr hw, ?_⟩
      rw [← renameEnv_push]
      exact stepItemsError_rename_imp p s hv (m.factsHold_bindMsg hf hw) hc hrest
    | letExpr e =>
      change m.stepItemsError (m.renameFD p s) (push (renameEnv p env)
        (evalExpr m.sem.ops (m.toEquivState (m.renameFD p s)) (m.toEquivState (m.renameFD p s)) (renameEnv p env) e)) rest
      rw [m.toEquivState_rename, evalExpr_equivariant, ← renameEnv_push]
      exact stepItemsError_rename_imp p s hv (m.factsHold_push hf _) hc herr
    | guard f =>
      refine ⟨?_, stepItemsError_rename_imp p s hv hf hc herr.2⟩
      rw [m.toEquivState_rename]
      exact (evalForm_equivariant p m.sem.ops _ _ env f).mpr herr.1
    | guardKeyAbsent msid tf ta kfs kes =>
      exact ⟨(m.guardKeyAbsent_rename p s env msid tf ta kfs kes).mpr herr.1,
             stepItemsError_rename_imp p s hv (m.factsHold_guardKeyAbsent hf herr.1) hc herr.2⟩
    | guardMsgTag lidx tf ta =>
      unfold checkStepItems at hc
      dsimp only at hc
      split at hc
      · rename_i hlt
        refine ⟨?_, stepItemsError_rename_imp p s hv (m.factsHold_guardMsgTag hf hlt herr.1) hc herr.2⟩
        change getField m.sem.ops (renameVal p (env lidx)) tf = Val.atom (m.sem.ops.atomVal ta)
        rw [getField_rename, herr.1]; rfl
      · cases hc
    | guardOneShot osIdx kes =>
      exact ⟨(m.guardOneShot_rename p s env osIdx kes).mpr herr.1,
             stepItemsError_rename_imp p s hv (m.factsHold_guardOneShot hf herr.1) hc herr.2⟩
    | guardNeqAtom e a =>
      refine ⟨?_, stepItemsError_rename_imp p s hv (m.factsHold_guardNeqAtom hf herr.1) hc herr.2⟩
      rw [m.toEquivState_rename, evalExpr_equivariant]
      intro h; exact herr.1 ((renameVal_injective p).mp h)
    | guardInMapDom mid kes =>
      exact ⟨(m.guardInMapDom_rename p s env mid kes).mpr herr.1,
             stepItemsError_rename_imp p s hv (m.factsHold_guardInMapDom hf herr.1) hc herr.2⟩
    | choose site =>
      unfold checkStepItems at hc
      dsimp only at hc
      split at hc
      · rename_i hsiteOk
        simp only [stepItemsError] at herr ⊢
        rw [m.evalChooseSite_equivariant p s env fIn site hv hf hsiteOk]
        cases hcs : m.evalChooseSite s env site with
        | none => trivial
        | some v =>
          rw [hcs] at herr
          simp only [Option.map_some]
          rw [← renameEnv_push]
          exact stepItemsError_rename_imp p s hv (m.factsHold_push hf v) hc herr
      · cases hc

/-! ### Section 11: Map/Msg Step Semantics, Inductive Invariant Proofs & Equivariance -/

def evalMapInit (s : m.RState) (env : Env sizes A) (mid : MapId) (mi : MapInit d FullVar) : Prop :=
  let sE := m.toEquivState s
  match mi with
  | .expr e =>
    ∀ k : MapKey sizes (m.ops.mapSchema mid).keyGroups,
      s.maps mid k = evalExpr m.sem.ops sE sE (pushList env (mapKeyToVals k)) e
  | .constRec fields =>
    ∀ k : MapKey sizes (m.ops.mapSchema mid).keyGroups,
      s.maps mid k = Val.fn (fields.map (fun (f, e) =>
        (Val.atom (m.sem.ops.atomVal f), evalExpr m.sem.ops sE sE (pushList env (mapKeyToVals k)) e)))

def evalMapStep (s t : m.RState) (env : Env sizes A) (mid : MapId) (ms : MapStep d FullVar) : Prop :=
  let sE := m.toEquivState s
  match ms with
  | .keep => t.maps mid = s.maps mid
  | .setEntry kes valE =>
    ∃ k : MapKey sizes (m.ops.mapSchema mid).keyGroups,
      mapKeyToVals k = kes.map (evalExpr m.sem.ops sE sE env) ∧
      ∀ k', t.maps mid k' = @ite _ (k' = k) (Classical.propDecidable _)
        (evalExpr m.sem.ops sE sE env valE) (s.maps mid k')
  | .updateFields kes us _ =>
    ∃ k : MapKey sizes (m.ops.mapSchema mid).keyGroups,
      mapKeyToVals k = kes.map (evalExpr m.sem.ops sE sE env) ∧
      ∀ k', t.maps mid k' = @ite _ (k' = k) (Classical.propDecidable _)
        (applyFieldUpdates m.sem.ops (s.maps mid k)
          (us.map (fun (f, e) => (f, evalExpr m.sem.ops sE sE env e))))
        (s.maps mid k')

def evalRecAddVal (s : m.RState) (env : Env sizes A) (rec : RecAdd d FullVar) : Val sizes A :=
  let sE := m.toEquivState s
  Val.fn (rec.fields.map (fun (f, e) => (Val.atom (m.sem.ops.atomVal f), evalExpr m.sem.ops sE sE env e)))

def evalMsgAdds (s : m.RState) (env : Env sizes A) (msid : MsgSetId) (recOpt : Option (RecAdd d FullVar)) : Val sizes A :=
  match recOpt with
  | none => s.msgs msid
  | some r => Val.cup (s.msgs msid) (Val.set [m.evalRecAddVal s env r])

def evalObsChoices (s : m.RState) :
    Env sizes A → List (KeyedChooseSite d FullVar MsgSetId) → Form d FullVar → Prop
  | env, [], form => evalForm m.sem.ops (m.toEquivState s) (m.toEquivState s) env form
  | env, site :: rest, form =>
    match m.evalChooseSite s env site with
    | none => False
    | some v => evalObsChoices s (push env v) rest form

def evalObs (s : m.RState) (obs : ObsSpec d FullVar MsgSetId) : Prop :=
  m.evalObsChoices s emptyEnv obs.choices obs.form

def branchHasError (b : StepB) (s : m.RState) : Prop :=
  m.stepItemsError s emptyEnv (m.ops.stepBranch b).items

def rawConcrete : System m.RState where
  initial s :=
    ∃ ib : InitB, ∃ ws : List (Val sizes A),
      let b := m.ops.initBranch ib
      evalBounds m.sem.ops (m.toEquivState s) (m.toEquivState s) emptyEnv b.bounds ws ∧
      evalForm m.sem.ops (m.toEquivState s) (m.toEquivState s) (pushList emptyEnv ws) b.guard ∧
      (∀ mid, m.evalMapInit s (pushList emptyEnv ws) mid (b.mapInits mid)) ∧
      (∀ msid, s.msgs msid = Val.set [])
  next s t :=
    ∃ b : StepB, ∃ envOut : Env sizes A,
      let sb := m.ops.stepBranch b
      m.evalStepItems s emptyEnv sb.items envOut ∧
      evalForm m.sem.ops (m.toEquivState s) (m.toEquivState t) envOut sb.coreForm ∧
      (∀ mid, m.evalMapStep s t envOut mid (sb.mapSteps mid)) ∧
      (∀ msid, t.msgs msid = m.evalMsgAdds s envOut msid (sb.msgAdds msid))
  safe s :=
    m.evalObs s m.ops.observation ∧ ∀ b, ¬ m.branchHasError b s

theorem initial_valid (s : m.RState) (hi : m.rawConcrete.initial s) : m.valid s := by
  rcases hi with ⟨ib, ws, _, _, hmi, hmsgs⟩
  have hv := m.opsValid
  simp only [checkOpsValid, Bool.and_eq_true] at hv
  have hib := List.all_eq_true.mp hv.1.1.1.1.2 ib (m.completeIB ib)
  refine ⟨fun msid => by rw [hmsgs msid]; exact Val.isSet_set [], ?_, ?_, ?_, ?_⟩
  · intro src _ m1 _ hm1
    rw [hmsgs src.msid, Val.mem_set_iff] at hm1; cases hm1
  · intro os _ src _ _ _ msg hm
    rw [hmsgs src.msid, Val.mem_set_iff] at hm; cases hm
  · intro pm hpm src _
    have hpmOk := List.all_eq_true.mp hib pm hpm
    have hinit := hmi pm.mapId
    unfold evalMapInit at hinit
    cases hm : (m.ops.initBranch ib).mapInits pm.mapId with
    | expr _ => rw [hm] at hpmOk; cases hpmOk
    | constRec fields =>
      rw [hm] at hpmOk hinit
      simp only [Bool.and_eq_true, beq_iff_eq] at hpmOk
      rcases hpmOk with ⟨⟨hnd, hfids⟩, hlu⟩
      have hnd' : (fields.map Prod.fst).Nodup := listNodupNat_sound hnd
      cases hl : lookupFieldExpr fields pm.activeField with
      | none => rw [hl] at hlu; cases hlu
      | some ae =>
        rw [hl] at hlu
        cases ae with
        | atom a =>
          simp only [beq_iff_eq] at hlu
          subst hlu
          have hmem_af : (pm.activeField, Expr.atom pm.sentinelAtom) ∈ fields := lookupFieldExpr_mem hl
          refine ⟨fun k => ?_, fun k hne => ?_⟩
          · rw [hinit k]
            let ps := fields.map (fun (f, e) => (f, evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s)
              (pushList (pushList emptyEnv ws) (mapKeyToVals k)) e))
            have hps_fst : ps.map Prod.fst = fields.map Prod.fst := by
              rw [List.map_map]; rfl
            have hhr := hasRecordFields_recLit m.sem.ops m.sem.atomVal_inj ps (hps_fst ▸ hnd')
            rw [hps_fst, hfids] at hhr
            simpa only [ps, List.map_map, Function.comp_def] using hhr
          · exfalso; apply hne
            rw [hinit k]
            let ps := fields.map (fun (f, e) => (f, evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s)
              (pushList (pushList emptyEnv ws) (mapKeyToVals k)) e))
            have hps_fst : ps.map Prod.fst = fields.map Prod.fst := by
              rw [List.map_map]; rfl
            have hmem_ps : (pm.activeField, Val.atom (m.sem.ops.atomVal pm.sentinelAtom)) ∈ ps :=
              List.mem_map.mpr ⟨(pm.activeField, Expr.atom pm.sentinelAtom), hmem_af, rfl⟩
            have hg := getField_recLit m.sem.ops m.sem.atomVal_inj ps (hps_fst ▸ hnd') hmem_ps
            simpa only [ps, List.map_map, Function.comp_def] using hg
        | _ => cases hlu
  · intro dr _ src _ msg hm
    rw [hmsgs dr.msid, Val.mem_set_iff] at hm; cases hm

-- Helper lemmas for `next_valid`.
private theorem mem_evalMsgAdds_iff {s : m.RState} {env : Env sizes A} {msid : MsgSetId}
    {recOpt : Option (RecAdd d FullVar)} (hset : Val.isSet (s.msgs msid)) (msg : Val sizes A) :
    Val.mem msg (m.evalMsgAdds s env msid recOpt) ↔
      Val.mem msg (s.msgs msid) ∨ ∃ r, recOpt = some r ∧ msg = m.evalRecAddVal s env r := by
  cases recOpt with
  | none => simp only [evalMsgAdds, reduceCtorEq, false_and, exists_false, or_false]
  | some r =>
    unfold evalMsgAdds
    rw [Val.mem_cup_iff hset (Val.isSet_set _), Val.mem_set_iff, List.mem_singleton]
    constructor
    · rintro (h | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨r, rfl, rfl⟩
    · rintro (h | ⟨r', hr', rfl⟩)
      · exact Or.inl h
      · injection hr' with hr; subst hr; exact Or.inr rfl

private theorem isSet_evalMsgAdds {s : m.RState} {env : Env sizes A} {msid : MsgSetId}
    {recOpt : Option (RecAdd d FullVar)} (hset : Val.isSet (s.msgs msid)) :
    Val.isSet (m.evalMsgAdds s env msid recOpt) := by
  cases recOpt with
  | none => exact hset
  | some _ => exact Val.isSet_cup hset (Val.isSet_set _)

private theorem recAdd_getField {s : m.RState} {env : Env sizes A} {rec : RecAdd d FullVar}
    (hnd : listNodupNat (rec.fields.map Prod.fst) = true) {fid : Nat} {e : Expr d FullVar}
    (hlu : lookupFieldExpr rec.fields fid = some e) :
    getField m.sem.ops (m.evalRecAddVal s env rec) fid =
      evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env e := by
  unfold evalRecAddVal
  let ps := rec.fields.map (fun (f, ex) => (f, evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env ex))
  have hfst : ps.map Prod.fst = rec.fields.map Prod.fst := by rw [List.map_map]; rfl
  have hmem : (fid, evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env e) ∈ ps :=
    List.mem_map.mpr ⟨(fid, e), lookupFieldExpr_mem hlu, rfl⟩
  have hg := getField_recLit m.sem.ops m.sem.atomVal_inj ps (hfst ▸ listNodupNat_sound hnd) hmem
  simpa only [ps, List.map_map, Function.comp_def] using hg

private theorem recAdd_getFields {s : m.RState} {env : Env sizes A} {rec : RecAdd d FullVar}
    (hnd : listNodupNat (rec.fields.map Prod.fst) = true) :
    ∀ {fids : List Nat} {es : List (Expr d FullVar)},
      collectFieldExprs rec.fields fids = some es →
      getFields m.sem.ops (m.evalRecAddVal s env rec) fids =
        es.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)
  | [], es, h => by
    simp only [collectFieldExprs, List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | f :: fs, es, h => by
    simp only [collectFieldExprs, List.mapM_cons, bind, Option.bind] at h
    cases hl : lookupFieldExpr rec.fields f with
    | none => rw [hl] at h; cases h
    | some e =>
      rw [hl] at h
      cases hr : fs.mapM (lookupFieldExpr rec.fields) with
      | none => rw [hr] at h; cases h
      | some rest =>
        rw [hr] at h
        injection h with hes
        subst hes
        simp only [getFields, List.map_cons]
        exact congr (congrArg List.cons (m.recAdd_getField hnd hl)) (recAdd_getFields hnd hr)

private theorem evalKeySlotExpr_eval {s : m.RState} {env : Env sizes A}
    {wkes : List (Expr d FullVar)} :
    ∀ {ks : List KeySlotSpec} {out : List (Expr d FullVar)},
      ks.mapM (evalKeySlotExpr wkes) = some out →
      out.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) =
        ks.map (m.evalKeySlot (wkes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)))
  | [], out, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | k :: ks, out, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hk : evalKeySlotExpr wkes k with
    | none => rw [hk] at h; cases h
    | some e =>
      rw [hk] at h
      cases hr : ks.mapM (evalKeySlotExpr wkes) with
      | none => rw [hr] at h; cases h
      | some rest =>
        rw [hr] at h; injection h with hout; subst hout
        simp only [List.map_cons]
        refine congr (congrArg List.cons ?_) (evalKeySlotExpr_eval hr)
        cases k with
        | constAtom a =>
          simp only [evalKeySlotExpr, Option.some.injEq] at hk; subst hk; rfl
        | mapKey i =>
          simp only [evalKeySlotExpr] at hk
          simp only [evalKeySlot, List.getD_eq_getElem?_getD, List.getElem?_map, hk, Option.map_some, Option.getD_some]

private theorem evalMapKeyBindingExpr_eval {s : m.RState} {env : Env sizes A}
    {mid : MapId} {kes : List (Expr d FullVar)} {k : MapKey sizes (m.ops.mapSchema mid).keyGroups}
    (hk : mapKeyToVals k = kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)) :
    ∀ {bs : List MapKeyBinding} {out : List (Expr d FullVar)},
      bs.mapM (evalMapKeyBindingExpr (m.ops.mapVar mid) kes) = some out →
      out.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) =
        bs.map (m.evalMapKeyBinding (mapKeyToVals k) (s.maps mid k))
  | [], out, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | b :: bs, out, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hb : evalMapKeyBindingExpr (m.ops.mapVar mid) kes b with
    | none => rw [hb] at h; cases h
    | some e =>
      rw [hb] at h
      cases hr : bs.mapM (evalMapKeyBindingExpr (m.ops.mapVar mid) kes) with
      | none => rw [hr] at h; cases h
      | some rest =>
        rw [hr] at h; injection h with hout; subst hout
        simp only [List.map_cons]
        refine congr (congrArg List.cons ?_) (evalMapKeyBindingExpr_eval hk hr)
        cases b with
        | mapKey i =>
          simp only [evalMapKeyBindingExpr] at hb
          simp only [evalMapKeyBinding, hk, List.getD_eq_getElem?_getD, List.getElem?_map, hb, Option.map_some, Option.getD_some]
        | entryField fid =>
          simp only [evalMapKeyBindingExpr, Option.some.injEq] at hb
          subst hb
          simp only [evalExpr, evalExpr_applyChainExpr, m.toEquivState_mapVar, ← hk, buildNestedMap_apply]
          rfl

private theorem checkNonFreshWrite_sound {s t : m.RState} {env : Env sizes A}
    {os : OneShotSpec MapId} {ms : MapStep d FullVar} {wkes : List (Expr d FullVar)}
    (hcheck : checkNonFreshWrite os ms = some wkes)
    (hstep : m.evalMapStep s t env os.mapId ms) :
    ∃ k : MapKey sizes (m.ops.mapSchema os.mapId).keyGroups,
      mapKeyToVals k = wkes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) ∧
      m.entryVal (t.maps os.mapId k) os.guardField ≠ Val.atom (m.sem.ops.atomVal os.freshAtom) ∧
      ∀ k', k' ≠ k → t.maps os.mapId k' = s.maps os.mapId k' := by
  unfold checkNonFreshWrite at hcheck
  cases hgf : os.guardField with
  | none =>
    cases ms with
    | keep => rw [hgf] at hcheck; cases hcheck
    | updateFields _ _ _ => rw [hgf] at hcheck; cases hcheck
    | setEntry kes valE =>
      cases valE with
      | atom a =>
        rw [hgf] at hcheck; dsimp only at hcheck
        split at hcheck
        · rename_i hne
          injection hcheck with hw; subst hw
          rcases hstep with ⟨k, hk, hup⟩
          refine ⟨k, hk, ?_, fun k' hne' => by simp only [hup k', hne', ↓reduceIte]⟩
          simp only [entryVal, hgf, hup k, ↓reduceIte, evalExpr]
          intro he
          have : a = os.freshAtom := m.sem.atomVal_inj a os.freshAtom (Val.atom_inj he)
          simp only [bne_iff_ne] at hne; exact hne this
        · cases hcheck
      | _ => rw [hgf] at hcheck; dsimp only at hcheck; cases hcheck
  | some gf =>
    cases ms with
    | keep => rw [hgf] at hcheck; cases hcheck
    | setEntry _ _ => rw [hgf] at hcheck; simp only at hcheck; cases hcheck
    | updateFields kes us pj =>
      rw [hgf] at hcheck; dsimp only at hcheck
      split at hcheck
      · rename_i hnd
        cases hlu : lookupFieldExpr us gf with
        | none => rw [hlu] at hcheck; cases hcheck
        | some e =>
          cases e with
          | atom a =>
            rw [hlu] at hcheck; dsimp only at hcheck
            split at hcheck
            · rename_i hne
              injection hcheck with hw; subst hw
              rcases hstep with ⟨k, hk, hup⟩
              refine ⟨k, hk, ?_, fun k' hne' => by simp only [hup k', hne', ↓reduceIte]⟩
              simp only [entryVal, hgf, hup k, ↓reduceIte]
              intro he
              have hval_ne : ∀ r : Val sizes A,
                  getField m.sem.ops (applyFieldUpdates m.sem.ops r
                    (us.map (fun (f, ex) => (f, evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env ex)))) gf ≠
                    Val.atom (m.sem.ops.atomVal os.freshAtom) := by
                intro r
                have hnd' := listNodupNat_sound hnd
                have hmem : (gf, Val.atom (m.sem.ops.atomVal a)) ∈
                    us.map (fun (f, ex) => (f, evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env ex)) :=
                  List.mem_map.mpr ⟨(gf, Expr.atom a), lookupFieldExpr_mem hlu, rfl⟩
                have haux : ∀ (r0 : Val sizes A) (l : List (Nat × Val sizes A)),
                    (l.map Prod.fst).Nodup → (gf, Val.atom (m.sem.ops.atomVal a)) ∈ l →
                    getField m.sem.ops (applyFieldUpdates m.sem.ops r0 l) gf ≠ Val.atom (m.sem.ops.atomVal os.freshAtom) := by
                  intro r0 l
                  induction l generalizing r0 with
                  | nil => intro _ hm; cases hm
                  | cons hd tl ih =>
                    rcases hd with ⟨f0, v0⟩
                    intro hnd_l hm_l
                    rw [List.map_cons, List.nodup_cons] at hnd_l
                    simp only [applyFieldUpdates]
                    rcases List.mem_cons.mp hm_l with heq | htl
                    · injection heq with hf0 hv0; subst hf0; subst hv0
                      have hkeep : ∀ (r1 : Val sizes A) (tl' : List (Nat × Val sizes A)),
                          gf ∉ tl'.map Prod.fst →
                          (∀ w, Val.mapsTo r1 (Val.atom (m.sem.ops.atomVal gf)) w → w = Val.atom (m.sem.ops.atomVal a)) →
                          ∀ w, Val.mapsTo (applyFieldUpdates m.sem.ops r1 tl') (Val.atom (m.sem.ops.atomVal gf)) w →
                            w = Val.atom (m.sem.ops.atomVal a) := by
                        intro r1 tl'
                        induction tl' generalizing r1 with
                        | nil => intro _ h w hw; exact h w hw
                        | cons p1 rest ih1 =>
                          rcases p1 with ⟨f1, v1⟩
                          intro hnm h
                          simp only [List.map_cons, List.mem_cons, not_or] at hnm
                          apply ih1 _ hnm.2
                          intro w hw
                          have hne_at : Val.atom (sizes := sizes) (m.sem.ops.atomVal gf) ≠ Val.atom (m.sem.ops.atomVal f1) :=
                            fun hx => hnm.1 (m.sem.atomVal_inj gf f1 (Val.atom_inj hx))
                          by_cases hfn1 : Val.isFn r1
                          · rcases (Val.mapsTo_update_iff hfn1 _ _ _ _).mp hw with ⟨he1, _, _⟩ | ⟨_, hm1⟩
                            · exact absurd he1 hne_at
                            · exact h w hm1
                          · exfalso
                            have herr : Val.update r1 (Val.atom (m.sem.ops.atomVal f1)) v1 = Val.err := by
                              induction r1 using Quotient.ind with
                              | _ rr =>
                                cases rr with
                                | fn _ => exact False.elim (hfn1 rfl)
                                | seq _ => exact False.elim (hfn1 rfl)
                                | _ => rfl
                            rw [herr] at hw; exact hw
                      have hstep1 : ∀ w, Val.mapsTo (Val.update r0 (Val.atom (m.sem.ops.atomVal gf)) (Val.atom (m.sem.ops.atomVal a)))
                          (Val.atom (m.sem.ops.atomVal gf)) w → w = Val.atom (m.sem.ops.atomVal a) := by
                        intro w hw
                        by_cases hfn0 : Val.isFn r0
                        · rcases (Val.mapsTo_update_iff hfn0 _ _ _ _).mp hw with ⟨_, rfl, _⟩ | ⟨hne0, _⟩
                          · rfl
                          · exact absurd rfl hne0
                        · exfalso
                          have herr : Val.update r0 (Val.atom (m.sem.ops.atomVal gf)) (Val.atom (m.sem.ops.atomVal a)) = Val.err := by
                            induction r0 using Quotient.ind with
                            | _ rr =>
                              cases rr with
                              | fn _ => exact False.elim (hfn0 rfl)
                              | seq _ => exact False.elim (hfn0 rfl)
                              | _ => rfl
                          rw [herr] at hw; exact hw
                      have hall := hkeep _ tl hnd_l.1 hstep1
                      intro hbad
                      unfold getField Val.apply Val.fnLookup at hbad
                      split at hbad
                      · rename_i hex
                        simp only [Option.getD_some] at hbad
                        have heq_a := hall _ (Classical.choose_spec hex).1
                        rw [heq_a] at hbad
                        have : a = os.freshAtom := m.sem.atomVal_inj a os.freshAtom (Val.atom_inj hbad)
                        simp only [bne_iff_ne] at hne; exact hne this
                      · simp only [Option.getD_none] at hbad
                        have hq : ValEq (K := Key sizes) (A := A) .err (.atom (m.sem.ops.atomVal os.freshAtom)) := Quotient.exact hbad
                        have hd : rawDepth (.err : RawVal (Key sizes) A) < 1 := Nat.zero_lt_one
                        exact (ValEq_iff_aux (n := 1) hd).mp hq
                    · exact ih _ hnd_l.2 htl
                have hfst_map : (us.map (fun (f, ex) => (f, evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env ex))).map Prod.fst =
                    us.map Prod.fst := by rw [List.map_map]; rfl
                exact haux r _ (hfst_map ▸ hnd') hmem
              exact hval_ne (s.maps os.mapId k) he
            · cases hcheck
          | _ => rw [hlu] at hcheck; dsimp only at hcheck; cases hcheck
      · cases hcheck

private theorem checkOneShotMapStepPreserved_sound {s t : m.RState} {env : Env sizes A}
    {os : OneShotSpec MapId} {ms : MapStep d FullVar}
    (hcheck : checkOneShotMapStepPreserved os ms = true)
    (hstep : m.evalMapStep s t env os.mapId ms)
    (k : MapKey sizes (m.ops.mapSchema os.mapId).keyGroups)
    (hfresh : m.entryVal (t.maps os.mapId k) os.guardField = Val.atom (m.sem.ops.atomVal os.freshAtom)) :
    m.entryVal (s.maps os.mapId k) os.guardField = Val.atom (m.sem.ops.atomVal os.freshAtom) := by
  unfold checkOneShotMapStepPreserved at hcheck
  cases hgf : os.guardField with
  | none =>
    rw [hgf] at hfresh
    cases ms with
    | keep => rw [hstep] at hfresh; exact hfresh
    | setEntry kes valE =>
      cases valE with
      | atom a =>
        rw [hgf] at hcheck; dsimp only at hcheck
        have hne : a ≠ os.freshAtom := by simp only [bne_iff_ne] at hcheck; exact hcheck
        rcases hstep with ⟨k0, _, hup⟩
        have hk := hup k
        by_cases heqk : k = k0
        · subst heqk
          rw [hk] at hfresh
          simp only [entryVal, ↓reduceIte, evalExpr] at hfresh
          exact absurd (m.sem.atomVal_inj a os.freshAtom (Val.atom_inj hfresh)) hne
        · simp only [hk, heqk, ↓reduceIte] at hfresh; exact hfresh
      | _ => rw [hgf] at hcheck; try dsimp only at hcheck; cases hcheck
    | updateFields _ _ _ => rw [hgf] at hcheck; try dsimp only at hcheck; cases hcheck
  | some gf =>
    rw [hgf] at hfresh
    cases ms with
    | keep => rw [hstep] at hfresh; exact hfresh
    | setEntry _ _ => rw [hgf] at hcheck; simp only at hcheck; cases hcheck
    | updateFields kes us pj =>
      rw [hgf] at hcheck; dsimp only at hcheck
      simp only [Bool.and_eq_true] at hcheck
      rcases hcheck with ⟨hnd, hluOk⟩
      cases hlu : lookupFieldExpr us gf with
      | none =>
        rcases hstep with ⟨k0, _, hup⟩
        have hk := hup k
        by_cases heqk : k = k0
        · subst heqk
          simp only [entryVal, hk, ↓reduceIte] at hfresh ⊢
          have hnm : gf ∉ us.map Prod.fst := by
            intro hm
            rcases List.mem_map.mp hm with ⟨⟨f0, e0⟩, hm0, hf0⟩
            dsimp only at hf0; subst hf0
            have hfind : ∃ p, us.find? (fun kv => kv.1 == f0) = some p := by
              cases hf : us.find? (fun kv => kv.1 == f0) with
              | some p => exact ⟨p, rfl⟩
              | none =>
                exfalso
                have hall := List.find?_eq_none.mp hf (f0, e0) hm0
                simp only [beq_self_eq_true, not_true_eq_false] at hall
            rcases hfind with ⟨p, hp⟩
            unfold lookupFieldExpr at hlu; rw [hp] at hlu; cases hlu
          have hkeep_ne : ∀ (r0 : Val sizes A) (l : List (Nat × Val sizes A)),
              gf ∉ l.map Prod.fst →
              getField m.sem.ops (applyFieldUpdates m.sem.ops r0 l) gf = Val.atom (m.sem.ops.atomVal os.freshAtom) →
              getField m.sem.ops r0 gf = Val.atom (m.sem.ops.atomVal os.freshAtom) := by
            intro r0 l
            induction l generalizing r0 with
            | nil => intro _ h; exact h
            | cons p1 tl ih =>
              rcases p1 with ⟨f1, v1⟩
              intro hnm1 h
              simp only [List.map_cons, List.mem_cons, not_or] at hnm1
              have hstep1 := ih _ hnm1.2 h
              by_cases hfn0 : Val.isFn r0
              · rwa [getField_update_ne m.sem.ops m.sem.atomVal_inj hfn0 hnm1.1] at hstep1
              · exfalso
                have herr : Val.update r0 (Val.atom (m.sem.ops.atomVal f1)) v1 = Val.err := by
                  induction r0 using Quotient.ind with
                  | _ rr =>
                    cases rr with
                    | fn _ => exact False.elim (hfn0 rfl)
                    | seq _ => exact False.elim (hfn0 rfl)
                    | _ => rfl
                rw [herr] at hstep1
                have herr2 : getField m.sem.ops (Val.err (sizes := sizes) (A := A)) gf = Val.err := by
                  unfold getField Val.apply Val.fnLookup
                  split
                  · rename_i hex; exfalso; exact (Classical.choose_spec hex).1
                  · rfl
                rw [herr2] at hstep1
                have hq : ValEq (K := Key sizes) (A := A) .err (.atom (m.sem.ops.atomVal os.freshAtom)) := Quotient.exact hstep1
                have hd : rawDepth (.err : RawVal (Key sizes) A) < 1 := Nat.zero_lt_one
                exact (ValEq_iff_aux (n := 1) hd).mp hq
          have hfst_map : (us.map (fun (f, ex) => (f, evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env ex))).map Prod.fst =
              us.map Prod.fst := by rw [List.map_map]; rfl
          exact hkeep_ne (s.maps os.mapId k) _ (hfst_map ▸ hnm) hfresh
        · simp only [hk, heqk, ↓reduceIte] at hfresh; exact hfresh
      | some e =>
        cases e with
        | atom a =>
          rw [hlu] at hluOk; dsimp only at hluOk
          have hnf : checkNonFreshWrite os (.updateFields kes us pj) = some kes := by
            unfold checkNonFreshWrite
            simp only [hgf, hnd, ↓reduceIte, hlu, hluOk]
          rcases m.checkNonFreshWrite_sound hnf hstep with ⟨k0, _, hne0, hoth⟩
          rw [hgf] at hne0
          by_cases heqk : k = k0
          · subst heqk; exact absurd hfresh hne0
          · rw [hoth k heqk] at hfresh; exact hfresh
        | _ => rw [hlu] at hluOk; dsimp only at hluOk; cases hluOk

private theorem next_valid_source {b : StepB} {s t : m.RState} {envOut : Env sizes A}
    {facts : StepFacts d FullVar MapId MsgSetId}
    (hv : m.valid s)
    (hfacts : m.factsHold s envOut facts)
    (hmsgsOk : m.allMsgs.all (fun msid =>
      match (m.ops.stepBranch b).msgAdds msid with
      | none => true
      | some r => checkRecAdd m.ops.mapVar m.ops.inv facts (m.ops.stepBranch b).mapSteps msid r) = true)
    (hmsgSteps : ∀ msid, t.msgs msid = m.evalMsgAdds s envOut msid ((m.ops.stepBranch b).msgAdds msid)) :
    ∀ src ∈ m.ops.inv.sources, m.holdsSource t src := by
  intro src hsrc_mem m1 m2 hm1 hm2 ht1 ht2 hk12
  rw [hmsgSteps src.msid, m.mem_evalMsgAdds_iff (hv.1 src.msid)] at hm1 hm2
  have hsrcIdx : ∃ idx, idx < m.ops.inv.sources.length ∧ m.ops.inv.sources[idx]? = some src := by
    rcases List.getElem_of_mem hsrc_mem with ⟨idx, hlt, heq⟩
    exact ⟨idx, hlt, by rw [List.getElem?_eq_getElem hlt, heq]⟩
  rcases hsrcIdx with ⟨srcIdx, hsrcLt, hsrcAt⟩
  have hrec_absent : ∀ r, (m.ops.stepBranch b).msgAdds src.msid = some r →
      getField m.sem.ops (m.evalRecAddVal s envOut r) src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom) →
      ∀ old, Val.mem old (s.msgs src.msid) →
        getField m.sem.ops old src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom) →
        getFields m.sem.ops old src.keyFields ≠ getFields m.sem.ops (m.evalRecAddVal s envOut r) src.keyFields := by
    intro r hr hrtag old hold hotag
    have hmsOk := List.all_eq_true.mp hmsgsOk src.msid (m.completeMsgs src.msid)
    rw [hr] at hmsOk
    have hrOk := hmsOk
    unfold checkRecAdd at hrOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hrOk
    rcases hrOk with ⟨⟨⟨⟨⟨hnd, hlenSrc⟩, _⟩, hsrcAll⟩, _⟩, _⟩
    have hltJ : srcIdx < r.srcJusts.length := hlenSrc ▸ hsrcLt
    have hzipMem : (srcIdx, (src, r.srcJusts[srcIdx]'hltJ)) ∈
        (List.range m.ops.inv.sources.length).zip (m.ops.inv.sources.zip r.srcJusts) := by
      rw [List.mem_iff_getElem]
      refine ⟨srcIdx, by simp only [List.length_zip, List.length_range]; omega, ?_⟩
      have hsrcEq : m.ops.inv.sources[srcIdx]'hsrcLt = src := by
        have := List.getElem?_eq_getElem hsrcLt; rw [hsrcAt] at this; exact Option.some.inj this.symm
      simp [hsrcEq]
    have hjOk := List.all_eq_true.mp hsrcAll _ hzipMem
    unfold checkSourceRecAdd at hjOk
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hjOk
    cases hjj : r.srcJusts[srcIdx]'hltJ with
    | diffTag =>
      rw [hjj] at hjOk; try dsimp only at hjOk
      cases hlu : lookupFieldExpr r.fields src.tagField with
      | none => rw [hlu] at hjOk; cases hjOk
      | some te =>
        rw [hlu] at hjOk; try dsimp only at hjOk
        cases te with
        | atom t =>
          simp only [bne_iff_ne] at hjOk
          have htg := m.recAdd_getField (s := s) (env := envOut) hnd hlu
          rw [htg] at hrtag
          exact absurd (m.sem.atomVal_inj t src.tagAtom (Val.atom_inj hrtag)) hjOk
        | _ => cases hjOk
    | byKeyAbsent =>
      rw [hjj] at hjOk; try dsimp only at hjOk
      cases hlu : lookupFieldExpr r.fields src.tagField with
      | none => rw [hlu] at hjOk; cases hjOk
      | some te =>
        cases hck : collectFieldExprs r.fields src.keyFields with
        | none => rw [hlu, hck] at hjOk; simp only at hjOk; cases te <;> cases hjOk
        | some rkes =>
          rw [hlu, hck] at hjOk; try dsimp only at hjOk
          cases te with
          | atom t =>
            simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at hjOk
            rcases hjOk with ⟨_, ⟨⟨atD, mid', tf', ta', kfs', kes'⟩, hkaMem, ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hsimp⟩, heq⟩⟩⟩
            have heq' := listExprEqSimple_sound heq
            rw [m.recAdd_getFields hnd hck, ← heq']
            exact (hfacts.2.2.1 atD src.msid src.tagField src.tagAtom src.keyFields kes' hkaMem).2 hsimp old hold hotag
          | _ => cases hjOk
    | byOneShot osIdx =>
      rw [hjj] at hjOk; try dsimp only at hjOk
      cases hosAt : m.ops.inv.oneShots[osIdx]? with
      | none => rw [hosAt] at hjOk; try dsimp only at hjOk; cases hjOk
      | some os =>
        cases hlu : lookupFieldExpr r.fields src.tagField with
        | none => rw [hosAt, hlu] at hjOk; simp only at hjOk; cases hjOk
        | some te =>
          cases hck : collectFieldExprs r.fields src.keyFields with
          | none => rw [hosAt, hlu, hck] at hjOk; simp only at hjOk; cases te <;> cases hjOk
          | some rkes =>
            rw [hosAt, hlu, hck] at hjOk; try dsimp only at hjOk
            cases te with
            | atom t =>
              simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hjOk
              rcases hjOk with ⟨⟨hsi, _⟩, ⟨⟨atD, oi, kes'⟩, hosMem, hpair⟩⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at hpair
              rcases hpair with ⟨⟨rfl, hsimp⟩, hmatch⟩
              cases hkm : os.keyMatch.mapM (evalKeySlotExpr (kes'.map (shiftSimple (facts.depth - atD)))) with
              | none => rw [hkm] at hmatch; cases hmatch
              | some expected =>
                rw [hkm] at hmatch
                have heq' := listExprEqSimple_sound hmatch
                rcases (hfacts.2.2.2.1 atD oi kes' hosMem).2 hsimp os hosAt with ⟨k, hk, hfresh⟩
                have hosInv := hv.2.2.1 os (List.mem_of_getElem? hosAt) src (hsi ▸ hsrcAt)
                have hkey_eq : getFields m.sem.ops (m.evalRecAddVal s envOut r) src.keyFields =
                    os.keyMatch.map (m.evalKeySlot (mapKeyToVals k)) := by
                  rw [m.recAdd_getFields hnd hck, ← heq', m.evalKeySlotExpr_eval hkm, ← hk]
                rw [hkey_eq]
                exact hosInv k hfresh old hold hotag
            | _ => cases hjOk
  rcases hm1 with h1 | ⟨r1, hr1, rfl⟩ <;> rcases hm2 with h2 | ⟨r2, hr2, rfl⟩
  · exact hv.2.1 src hsrc_mem m1 m2 h1 h2 ht1 ht2 hk12
  · exact absurd hk12 (hrec_absent r2 hr2 ht2 m1 h1 ht1)
  · exact absurd hk12.symm (hrec_absent r1 hr1 ht1 m2 h2 ht2)
  · rw [hr1] at hr2; injection hr2 with hrr; subst hrr; rfl

private theorem next_valid_oneShot {b : StepB} {s t : m.RState} {envOut : Env sizes A}
    {facts : StepFacts d FullVar MapId MsgSetId}
    (hv : m.valid s)
    (hosWfAll : m.ops.inv.oneShots.all (fun os =>
      os.sourceIdx < m.ops.inv.sources.length &&
      (List.range (m.ops.mapSchema os.mapId).keyGroups.length).all (fun i =>
        os.keyMatch.any (fun ks => match ks with | .mapKey j => j == i | .constAtom _ => false))) = true)
    (hfacts : m.factsHold s envOut facts)
    (hosStepOk : m.ops.inv.oneShots.all (fun os =>
      checkOneShotMapStepPreserved os ((m.ops.stepBranch b).mapSteps os.mapId)) = true)
    (hmsgsOk : m.allMsgs.all (fun msid =>
      match (m.ops.stepBranch b).msgAdds msid with
      | none => true
      | some r => checkRecAdd m.ops.mapVar m.ops.inv facts (m.ops.stepBranch b).mapSteps msid r) = true)
    (hmapSteps : ∀ mid, m.evalMapStep s t envOut mid ((m.ops.stepBranch b).mapSteps mid))
    (hmsgSteps : ∀ msid, t.msgs msid = m.evalMsgAdds s envOut msid ((m.ops.stepBranch b).msgAdds msid)) :
    ∀ os ∈ m.ops.inv.oneShots, ∀ src, m.ops.inv.sources[os.sourceIdx]? = some src → m.holdsOneShot t os src := by
  intro os hos_mem src hsrc_at k hfresh msg hmsg htag
  have hosStep := List.all_eq_true.mp hosStepOk os hos_mem
  have hfresh_s := m.checkOneShotMapStepPreserved_sound hosStep (hmapSteps os.mapId) k hfresh
  rw [hmsgSteps src.msid, m.mem_evalMsgAdds_iff (hv.1 src.msid)] at hmsg
  rcases hmsg with hold | ⟨r, hr, rfl⟩
  · exact hv.2.2.1 os hos_mem src hsrc_at k hfresh_s msg hold htag
  · have hmsOk := List.all_eq_true.mp hmsgsOk src.msid (m.completeMsgs src.msid)
    rw [hr] at hmsOk
    unfold checkRecAdd at hmsOk
    simp only [Bool.and_eq_true] at hmsOk
    rcases hmsOk with ⟨⟨⟨⟨⟨hnd, _⟩, _⟩, _⟩, hosRecAll⟩, _⟩
    have hosRec := List.all_eq_true.mp hosRecAll os hos_mem
    rw [hsrc_at] at hosRec
    dsimp only at hosRec
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hosRec
    unfold checkOneShotRecAdd at hosRec
    cases hlu : lookupFieldExpr r.fields src.tagField with
    | none => rw [hlu] at hosRec; try dsimp only at hosRec; cases hosRec
    | some te =>
      rw [hlu] at hosRec; try dsimp only at hosRec
      cases te with
      | atom t =>
        dsimp only at hosRec
        by_cases hne_t : (t != src.tagAtom) = true
        · simp only [bne_iff_ne] at hne_t
          have htg := m.recAdd_getField (s := s) (env := envOut) hnd hlu
          rw [htg] at htag
          exact absurd (m.sem.atomVal_inj t src.tagAtom (Val.atom_inj htag)) hne_t
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hne_t)] at hosRec
          cases hck : collectFieldExprs r.fields src.keyFields with
          | none => rw [hck] at hosRec; cases hosRec
          | some rkes =>
            rw [hck] at hosRec
            simp only [Bool.or_eq_true] at hosRec
            rcases hosRec with hdisj | hclear
            · simp only [List.any_eq_true] at hdisj
              rcases hdisj with ⟨⟨ks, rke⟩, hzip, hksOk⟩
              cases ks with
              | mapKey _ => cases hksOk
              | constAtom a =>
                intro hkeq
                rw [m.recAdd_getFields hnd hck] at hkeq
                have hcoord := zip_mem_eq_of_map_eq
                  (f := m.evalKeySlot (mapKeyToVals k))
                  (g := evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) envOut) hkeq.symm hzip
                simp only [evalKeySlot] at hcoord
                simp only [Bool.or_eq_true] at hksOk
                rcases hksOk with hlit | hna
                · cases rke with
                  | atom b =>
                    simp only [bne_iff_ne] at hlit
                    exact hlit (m.sem.atomVal_inj b a (Val.atom_inj hcoord.symm))
                  | _ => cases hlit
                · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hna
                  rcases hna with ⟨⟨atD, fe, fa⟩, hnaMem, ⟨rfl, hsimp⟩, heq⟩
                  have heq' := exprEqSimple_sound heq
                  have hne := (hfacts.2.2.2.2.1 atD fe fa hnaMem).2 hsimp
                  rw [heq', ← hcoord] at hne
                  exact hne rfl
            · cases hnf : checkNonFreshWrite os ((m.ops.stepBranch b).mapSteps os.mapId) with
              | none => rw [hnf] at hclear; cases hclear
              | some wkes =>
                rw [hnf] at hclear; dsimp only at hclear
                cases hkm : os.keyMatch.mapM (evalKeySlotExpr wkes) with
                | none => rw [hkm] at hclear; cases hclear
                | some expected =>
                  rw [hkm] at hclear; dsimp only at hclear
                  have heq' := listExprEqSimple_sound hclear
                  rcases m.checkNonFreshWrite_sound hnf (hmapSteps os.mapId) with ⟨k0, hk0, hne0, _⟩
                  intro hkeq
                  rw [m.recAdd_getFields hnd hck, heq', m.evalKeySlotExpr_eval hkm, ← hk0] at hkeq
                  have hosWf := List.all_eq_true.mp hosWfAll os hos_mem
                  simp only [Bool.and_eq_true] at hosWf
                  have hlenVals : ∀ {ms : List (GroupMask d)} (kx : MapKey sizes ms),
                      (mapKeyToVals (A := A) kx).length = ms.length := by
                    intro ms kx
                    induction ms with
                    | nil => rfl
                    | cons _ _ ih => rcases kx with ⟨_, ks⟩; simp only [mapKeyToVals, List.length_cons, ih]
                  have hvalsEq : mapKeyToVals (A := A) k = mapKeyToVals (A := A) k0 := by
                    apply List.ext_getElem (by rw [hlenVals k, hlenVals k0])
                    intro idx hi1 hi2
                    have hiLen : idx < (m.ops.mapSchema os.mapId).keyGroups.length := by
                      rwa [hlenVals k] at hi1
                    have hallIdx := List.all_eq_true.mp hosWf.2 idx (List.mem_range.mpr hiLen)
                    simp only [List.any_eq_true] at hallIdx
                    rcases hallIdx with ⟨ks, hksMem, hksEq⟩
                    cases ks with
                    | constAtom _ => cases hksEq
                    | mapKey j =>
                      simp only [beq_iff_eq] at hksEq; subst hksEq
                      rcases List.getElem_of_mem hksMem with ⟨pos, hposLt, hposEq⟩
                      have hposElem := congrArg (fun l => l[pos]?) hkeq
                      simp only [List.getElem?_map, List.getElem?_eq_getElem hposLt, hposEq, Option.map_some,
                        Option.some.injEq, evalKeySlot, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.getD_some] at hposElem
                      exact hposElem.symm
                  have hkk0 : k = k0 := mapKeyToVals_injective hvalsEq
                  subst hkk0
                  exact absurd hfresh hne0
      | _ => cases hosRec

private theorem next_valid_provMap {b : StepB} {s t : m.RState} {envOut : Env sizes A}
    {facts : StepFacts d FullVar MapId MsgSetId}
    (hv : m.valid s)
    (hfacts : m.factsHold s envOut facts)
    (hpmStepOk : m.ops.inv.provMaps.all (fun pm =>
      checkProvMapStep m.ops.inv facts pm ((m.ops.stepBranch b).mapSteps pm.mapId)) = true)
    (hmapSteps : ∀ mid, m.evalMapStep s t envOut mid ((m.ops.stepBranch b).mapSteps mid))
    (hmono : ∀ msid msg, Val.mem msg (s.msgs msid) → Val.mem msg (t.msgs msid)) :
    ∀ pm ∈ m.ops.inv.provMaps, ∀ src, m.ops.inv.sources[pm.sourceIdx]? = some src → m.holdsProvMap t pm src := by
  intro pm hpm_mem src hsrc_at
  have hpmStep := List.all_eq_true.mp hpmStepOk pm hpm_mem
  have hpm_s := hv.2.2.2.1 pm hpm_mem src hsrc_at
  have hstep := hmapSteps pm.mapId
  unfold checkProvMapStep at hpmStep
  cases hms : (m.ops.stepBranch b).mapSteps pm.mapId with
  | keep =>
    rw [hms] at hstep
    refine ⟨fun k => by rw [hstep]; exact hpm_s.1 k, fun k hact => ?_⟩
    rw [hstep] at hact ⊢
    rcases hpm_s.2 k hact with ⟨w, hw, hwt, hwk, hwv⟩
    exact ⟨w, hmono src.msid w hw, hwt, hwk, hwv⟩
  | setEntry _ _ => rw [hms] at hpmStep; cases hpmStep
  | updateFields kes us just =>
    rw [hms] at hpmStep hstep
    simp only [Bool.and_eq_true] at hpmStep
    rcases hpmStep with ⟨hndUs, hjOk⟩
    rcases hstep with ⟨k0, hk0, hup⟩
    let evalUs := us.map (fun (f, e) => (f, evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) envOut e))
    have hfstUs : evalUs.map Prod.fst = us.map Prod.fst := by rw [List.map_map]; rfl
    refine ⟨fun k => ?_, fun k hact => ?_⟩
    · rw [hup k]
      split
      · subst_vars; exact hasRecordFields_applyFieldUpdates m.sem.ops evalUs (hpm_s.1 k)
      · exact hpm_s.1 k
    · by_cases heqk : k = k0
      · subst heqk
        simp only [hup k, ↓reduceIte] at hact ⊢
        cases just with
        | untouched =>
          have hall := List.all_eq_true.mp hjOk
          have hnot_in : ∀ f, f ∈ (pm.activeField :: pm.valField ::
              pm.keyBindings.filterMap (fun b => match b with | .entryField ef => some ef | .mapKey _ => none)) →
              f ∉ evalUs.map Prod.fst := by
            intro f hf hmem
            rw [hfstUs] at hmem
            rcases List.mem_map.mp hmem with ⟨⟨f', e'⟩, hm', hf'⟩
            dsimp only at hf'; subst hf'
            have hno := hall (f', e') hm'
            simp only [Bool.not_eq_true'] at hno
            have hc : (pm.activeField :: pm.valField ::
                pm.keyBindings.filterMap (fun b => match b with | .entryField ef => some ef | .mapKey _ => none)).contains f' = true :=
              List.elem_eq_true_of_mem hf
            rw [hno] at hc; cases hc
          have haf_nm := hnot_in pm.activeField (List.mem_cons_self ..)
          have hvf_nm := hnot_in pm.valField (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          rw [getField_applyFieldUpdates_not_mem m.sem.ops m.sem.atomVal_inj evalUs (hpm_s.1 k) haf_nm] at hact
          rcases hpm_s.2 k hact with ⟨w, hw, hwt, hwk, hwv⟩
          refine ⟨w, hmono src.msid w hw, hwt, ?_, ?_⟩
          · rw [hwk]
            apply List.map_congr_left
            intro kb hkb
            cases kb with
            | mapKey i => rfl
            | entryField ef =>
              have hef_nm : ef ∉ evalUs.map Prod.fst := hnot_in ef (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_filterMap.mpr ⟨.entryField ef, hkb, rfl⟩)))
              exact (getField_applyFieldUpdates_not_mem m.sem.ops m.sem.atomVal_inj evalUs (hpm_s.1 k) hef_nm).symm
          · rw [getField_applyFieldUpdates_not_mem m.sem.ops m.sem.atomVal_inj evalUs (hpm_s.1 k) hvf_nm, hwv]
        | resetSentinel =>
          simp only [Bool.and_eq_true] at hjOk
          rcases hjOk with ⟨hafIn, hlu⟩
          cases hl : lookupFieldExpr us pm.activeField with
          | none => rw [hl] at hlu; cases hlu
          | some ae =>
            rw [hl] at hlu
            cases ae with
            | atom a =>
              simp only [beq_iff_eq] at hlu; subst hlu
              have hmem_eval : (pm.activeField, Val.atom (m.sem.ops.atomVal pm.sentinelAtom)) ∈ evalUs :=
                List.mem_map.mpr ⟨(pm.activeField, Expr.atom pm.sentinelAtom), lookupFieldExpr_mem hl, rfl⟩
              have hg := getField_applyFieldUpdates_mem m.sem.ops m.sem.atomVal_inj evalUs (hpm_s.1 k)
                (hfstUs ▸ listNodupNat_sound hndUs) (List.mem_of_elem_eq_true hafIn) hmem_eval
              exact absurd hg hact
            | _ => cases hlu
        | fromSourceMsg bd =>
          rw [hsrc_at] at hjOk; try dsimp only at hjOk
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq, and_assoc] at hjOk
          rcases hjOk with ⟨_, ⟨⟨b1, mid1⟩, hml1, hb1, hmid1⟩, ⟨⟨b2, tf2, ta2⟩, hmt2, hb2, htf2, hta2⟩, hlenKb, hkbAll, hvfIn, hvfLu⟩
          have hml1' : (bd, src.msid) ∈ facts.msgLocals := by rw [← hb1, ← hmid1]; exact hml1
          have hmt2' : (bd, src.tagField, src.tagAtom) ∈ facts.msgTags := by rw [← hb2, ← htf2, ← hta2]; exact hmt2
          have hmlH := hfacts.1 bd src.msid hml1'
          have hmtH := hfacts.2.1 bd src.tagField src.tagAtom hmt2'
          let w := envOut (facts.depth - 1 - bd)
          refine ⟨w, hmono src.msid w hmlH.2, hmtH.2, ?_, ?_⟩
          · apply List.ext_getElem (by simp only [getFields, List.length_map, hlenKb])
            intro i hi1 hi2
            simp only [getFields, List.getElem_map]
            have hiKb : i < pm.keyBindings.length := by simpa only [List.length_map] using hi2
            have hiSf : i < src.keyFields.length := by simpa only [getFields, List.length_map] using hi1
            have hzipMem : (pm.keyBindings[i]'hiKb, src.keyFields[i]'hiSf) ∈ pm.keyBindings.zip src.keyFields := by
              rw [List.mem_iff_getElem]; refine ⟨i, by simp only [List.length_zip]; omega, by simp⟩
            have hpair := List.all_eq_true.mp hkbAll _ hzipMem
            cases hkb_i : pm.keyBindings[i]'hiKb with
            | mapKey idx =>
              rw [hkb_i] at hpair; try dsimp only at hpair
              cases hke_i : kes[idx]? with
              | none => rw [hke_i] at hpair; try dsimp only at hpair; cases hpair
              | some ke =>
                rw [hke_i] at hpair; try dsimp only at hpair
                have heq := exprEqSimple_sound hpair
                simp only [evalMapKeyBinding, hk0, List.getD_eq_getElem?_getD, List.getElem?_map, hke_i,
                  Option.map_some, Option.getD_some, heq, evalExpr]
                rfl
            | entryField ef =>
              rw [hkb_i] at hpair; try dsimp only at hpair
              simp only [Bool.and_eq_true] at hpair
              rcases hpair with ⟨hefIn, hluEf⟩
              cases hlu : lookupFieldExpr us ef with
              | none => rw [hlu] at hluEf; try dsimp only at hluEf; cases hluEf
              | some ue =>
                rw [hlu] at hluEf; try dsimp only at hluEf
                have heq := exprEqSimple_sound hluEf
                have hmem_eval : (ef, evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) envOut ue) ∈ evalUs :=
                  List.mem_map.mpr ⟨(ef, ue), lookupFieldExpr_mem hlu, rfl⟩
                have hg := getField_applyFieldUpdates_mem m.sem.ops m.sem.atomVal_inj evalUs (hpm_s.1 k)
                  (hfstUs ▸ listNodupNat_sound hndUs) (List.mem_of_elem_eq_true hefIn) hmem_eval
                change getField m.sem.ops w (src.keyFields[i]'hiSf) =
                  getField m.sem.ops (applyFieldUpdates m.sem.ops (s.maps pm.mapId k) evalUs) ef
                rw [hg, heq]; rfl
          · cases hlu : lookupFieldExpr us pm.valField with
            | none => rw [hlu] at hvfLu; try dsimp only at hvfLu; cases hvfLu
            | some ve =>
              rw [hlu] at hvfLu; try dsimp only at hvfLu
              have heq := exprEqSimple_sound hvfLu
              have hmem_eval : (pm.valField, evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) envOut ve) ∈ evalUs :=
                List.mem_map.mpr ⟨(pm.valField, ve), lookupFieldExpr_mem hlu, rfl⟩
              have hg := getField_applyFieldUpdates_mem m.sem.ops m.sem.atomVal_inj evalUs (hpm_s.1 k)
                (hfstUs ▸ listNodupNat_sound hndUs) (List.mem_of_elem_eq_true hvfIn) hmem_eval
              change getField m.sem.ops w src.valField =
                getField m.sem.ops (applyFieldUpdates m.sem.ops (s.maps pm.mapId k) evalUs) pm.valField
              rw [hg, heq]; rfl
      · simp only [hup k, heqk, ↓reduceIte] at hact ⊢
        rcases hpm_s.2 k hact with ⟨w, hw, hwt, hwk, hwv⟩
        exact ⟨w, hmono src.msid w hw, hwt, hwk, hwv⟩

private theorem next_valid_derived {b : StepB} {s t : m.RState} {envOut : Env sizes A}
    {facts : StepFacts d FullVar MapId MsgSetId}
    (hv : m.valid s)
    (hfacts : m.factsHold s envOut facts)
    (hmsgsOk : m.allMsgs.all (fun msid =>
      match (m.ops.stepBranch b).msgAdds msid with
      | none => true
      | some r => checkRecAdd m.ops.mapVar m.ops.inv facts (m.ops.stepBranch b).mapSteps msid r) = true)
    (hmsgSteps : ∀ msid, t.msgs msid = m.evalMsgAdds s envOut msid ((m.ops.stepBranch b).msgAdds msid))
    (hmono : ∀ msid msg, Val.mem msg (s.msgs msid) → Val.mem msg (t.msgs msid)) :
    ∀ dr ∈ m.ops.inv.derived, ∀ src, m.ops.inv.sources[dr.sourceIdx]? = some src → m.holdsDerived t dr src := by
  intro dr hdr_mem src hsrc_at msg hmsg htag hact
  rw [hmsgSteps dr.msid, m.mem_evalMsgAdds_iff (hv.1 dr.msid)] at hmsg
  rcases hmsg with hold | ⟨r, hr, rfl⟩
  · rcases hv.2.2.2.2 dr hdr_mem src hsrc_at msg hold htag hact with ⟨w, hw, hwt, hwk, hwv⟩
    exact ⟨w, hmono src.msid w hw, hwt, hwk, hwv⟩
  · have hmsOk := List.all_eq_true.mp hmsgsOk dr.msid (m.completeMsgs dr.msid)
    rw [hr] at hmsOk
    unfold checkRecAdd at hmsOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hmsOk
    rcases hmsOk with ⟨⟨⟨⟨⟨hnd, _⟩, hlenDr⟩, _⟩, _⟩, hdrAll⟩
    rcases List.getElem_of_mem hdr_mem with ⟨drIdx, hdrLt, hdrEq⟩
    have hltJ : drIdx < r.drJusts.length := hlenDr ▸ hdrLt
    have hzipMem : (dr, r.drJusts[drIdx]'hltJ) ∈ m.ops.inv.derived.zip r.drJusts := by
      rw [List.mem_iff_getElem]; refine ⟨drIdx, by simp only [List.length_zip]; omega, by simp [hdrEq]⟩
    have hjOk := List.all_eq_true.mp hdrAll _ hzipMem
    unfold checkDerivedRecAdd at hjOk
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hjOk
    cases hjj : r.drJusts[drIdx]'hltJ with
    | diffTag =>
      rw [hjj] at hjOk; try dsimp only at hjOk
      cases hlu : lookupFieldExpr r.fields dr.tagField with
      | none => rw [hlu] at hjOk; cases hjOk
      | some te =>
        rw [hlu] at hjOk; try dsimp only at hjOk
        cases te with
        | atom t =>
          simp only [bne_iff_ne] at hjOk
          have htg := m.recAdd_getField (s := s) (env := envOut) hnd hlu
          rw [htg] at htag
          exact absurd (m.sem.atomVal_inj t dr.tagAtom (Val.atom_inj htag)) hjOk
        | _ => cases hjOk
    | inactiveSentinel =>
      rw [hjj] at hjOk; try dsimp only at hjOk
      cases haf : dr.activeField with
      | none => rw [haf] at hjOk; try dsimp only at hjOk; cases hjOk
      | some af =>
        cases hsa : dr.sentinelAtom with
        | none => rw [haf, hsa] at hjOk; try dsimp only at hjOk; cases hjOk
        | some sa =>
          rw [haf, hsa] at hjOk; try dsimp only at hjOk
          cases hlu : lookupFieldExpr r.fields af with
          | none => rw [hlu] at hjOk; try dsimp only at hjOk; cases hjOk
          | some ae =>
            rw [hlu] at hjOk; try dsimp only at hjOk
            cases ae with
            | atom a =>
              simp only [beq_iff_eq] at hjOk; subst hjOk
              have hgf := m.recAdd_getField (s := s) (env := envOut) hnd hlu
              unfold isActiveEntry at hact
              rw [haf, hsa] at hact
              exact absurd hgf hact
            | _ => cases hjOk
    | fromProvMap pmIdx kes =>
      rw [hjj] at hjOk; try dsimp only at hjOk
      cases hpmAt : m.ops.inv.provMaps[pmIdx]? with
      | none => rw [hpmAt] at hjOk; try dsimp only at hjOk; cases hjOk
      | some pm =>
        cases hck : collectFieldExprs r.fields dr.keyFields with
        | none => rw [hpmAt, hck] at hjOk; try dsimp only at hjOk; cases hjOk
        | some rkes =>
          cases hluV : lookupFieldExpr r.fields dr.valField with
          | none => rw [hpmAt, hck, hluV] at hjOk; try dsimp only at hjOk; cases hjOk
          | some rve =>
            rw [hpmAt, hck, hluV] at hjOk; try dsimp only at hjOk
            simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq, and_assoc] at hjOk
            rcases hjOk with ⟨hsi, ⟨⟨atD, mid', dkes⟩, hdomMem, hmidEq, hsimp, hdomEq⟩, hactMatch, hkeysMatch, hveEq⟩
            have hdomMem' : (atD, pm.mapId, dkes) ∈ facts.inMapDoms := by rw [← hmidEq]; exact hdomMem
            have hdomEq' := listExprEqSimple_sound hdomEq
            rcases (hfacts.2.2.2.2.2 atD pm.mapId dkes hdomMem').2 hsimp with ⟨k, hk⟩
            rw [hdomEq'] at hk
            have hpmInv := hv.2.2.2.1 pm (List.mem_of_getElem? hpmAt) src (hsi ▸ hsrc_at)
            have hpmAct : getField m.sem.ops (s.maps pm.mapId k) pm.activeField ≠
                Val.atom (m.sem.ops.atomVal pm.sentinelAtom) := by
              cases haf : dr.activeField with
              | none => rw [haf] at hactMatch; cases hactMatch
              | some daf =>
                cases hsa : dr.sentinelAtom with
                | none => rw [haf, hsa] at hactMatch; cases hactMatch
                | some dsa =>
                  rw [haf, hsa] at hactMatch
                  simp only [Bool.and_eq_true, beq_iff_eq] at hactMatch
                  rcases hactMatch with ⟨rfl, hluA⟩
                  cases hluAf : lookupFieldExpr r.fields daf with
                  | none => rw [hluAf] at hluA; cases hluA
                  | some rae =>
                    rw [hluAf] at hluA
                    have haeEq := exprEqSimple_sound hluA
                    unfold isActiveEntry at hact
                    rw [haf, hsa] at hact; dsimp only at hact
                    have hgf := m.recAdd_getField (s := s) (env := envOut) hnd hluAf
                    rw [haeEq] at hgf
                    simp only [evalExpr, evalExpr_applyChainExpr, m.toEquivState_mapVar, ← hk, buildNestedMap_apply] at hgf
                    change getField m.sem.ops (m.evalRecAddVal s envOut r) daf =
                      getField m.sem.ops (s.maps pm.mapId k) pm.activeField at hgf
                    rwa [hgf] at hact
            rcases hpmInv.2 k hpmAct with ⟨w, hw, hwt, hwk, hwv⟩
            refine ⟨w, hmono src.msid w hw, hwt, ?_, ?_⟩
            · cases hkb : pm.keyBindings.mapM (evalMapKeyBindingExpr (m.ops.mapVar pm.mapId) kes) with
              | none => rw [hkb] at hkeysMatch; cases hkeysMatch
              | some expected =>
                rw [hkb] at hkeysMatch
                have hkeq := listExprEqSimple_sound hkeysMatch
                rw [hwk, m.recAdd_getFields hnd hck, hkeq, m.evalMapKeyBindingExpr_eval hk hkb]
            · have hveEq' := exprEqSimple_sound hveEq
              have hgf := m.recAdd_getField (s := s) (env := envOut) hnd hluV
              rw [hveEq'] at hgf
              simp only [evalExpr, evalExpr_applyChainExpr, m.toEquivState_mapVar, ← hk, buildNestedMap_apply] at hgf
              rw [hwv]; exact hgf.symm
    | fromSourceMsg bd =>
      rw [hjj] at hjOk; try dsimp only at hjOk
      rw [hsrc_at] at hjOk; try dsimp only at hjOk
      cases hck : collectFieldExprs r.fields dr.keyFields with
      | none => rw [hck] at hjOk; try dsimp only at hjOk; cases hjOk
      | some rkes =>
        cases hluV : lookupFieldExpr r.fields dr.valField with
        | none => rw [hck, hluV] at hjOk; try dsimp only at hjOk; cases hjOk
        | some rve =>
          rw [hck, hluV] at hjOk; try dsimp only at hjOk
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq, and_assoc] at hjOk
          rcases hjOk with ⟨_, ⟨⟨b1, mid1⟩, hml1, hb1, hmid1⟩, ⟨⟨b2, tf2, ta2⟩, hmt2, hb2, htf2, hta2⟩, hkEq, hvEq⟩
          have hml1' : (bd, src.msid) ∈ facts.msgLocals := by rw [← hb1, ← hmid1]; exact hml1
          have hmt2' : (bd, src.tagField, src.tagAtom) ∈ facts.msgTags := by rw [← hb2, ← htf2, ← hta2]; exact hmt2
          have hmlH := hfacts.1 bd src.msid hml1'
          have hmtH := hfacts.2.1 bd src.tagField src.tagAtom hmt2'
          let w := envOut (facts.depth - 1 - bd)
          refine ⟨w, hmono src.msid w hmlH.2, hmtH.2, ?_, ?_⟩
          · have hkEq' := listExprEqSimple_sound hkEq
            rw [m.recAdd_getFields hnd hck, hkEq', List.map_map]
            rfl
          · have hvEq' := exprEqSimple_sound hvEq
            rw [m.recAdd_getField hnd hluV, hvEq']
            rfl

theorem next_valid (s t : m.RState) (hv : m.valid s) (hn : m.rawConcrete.next s t) : m.valid t := by
  rcases hn with ⟨b, envOut, hitems, _, hmapSteps, hmsgSteps⟩
  have hvOps := m.opsValid
  simp only [checkOpsValid, checkInvWellFormed, Bool.and_eq_true] at hvOps
  have hbOk := List.all_eq_true.mp hvOps.1.1.1.2 b (m.completeB b)
  unfold checkStepBranchValid at hbOk
  cases hci : checkStepItems m.ops.inv {} (m.ops.stepBranch b).items with
  | none => rw [hci] at hbOk; cases hbOk
  | some facts =>
    rw [hci] at hbOk
    simp only [Bool.and_eq_true] at hbOk
    rcases hbOk with ⟨⟨hosStepOk, hpmStepOk⟩, hmsgsOk⟩
    have hfacts : m.factsHold s envOut facts := m.evalStepItems_factsHold (m.factsHold_empty s emptyEnv) hci hitems
    have hsets_t : ∀ msid, Val.isSet (t.msgs msid) := fun msid => by
      rw [hmsgSteps msid]; exact m.isSet_evalMsgAdds (hv.1 msid)
    have hmono : ∀ msid msg, Val.mem msg (s.msgs msid) → Val.mem msg (t.msgs msid) := fun msid msg hm => by
      rw [hmsgSteps msid, m.mem_evalMsgAdds_iff (hv.1 msid)]; exact Or.inl hm
    exact ⟨hsets_t,
      m.next_valid_source hv hfacts hmsgsOk hmsgSteps,
      m.next_valid_oneShot hv hvOps.1.1.1.1.1.2.1.1 hfacts hosStepOk hmsgsOk hmapSteps hmsgSteps,
      m.next_valid_provMap hv hfacts hpmStepOk hmapSteps hmono,
      m.next_valid_derived hv hfacts hmsgsOk hmsgSteps hmono⟩

/-! ### Section 12: Orbit Quotient, ValidRestriction Bridge & Constrained Certificates -/

private theorem evalMapInit_rename (p : GroupPerm sizes) (s : m.RState) (env : Env sizes A)
    (mid : MapId) (mi : MapInit d FullVar) :
    m.evalMapInit (m.renameFD p s) (renameEnv p env) mid mi ↔ m.evalMapInit s env mid mi := by
  unfold evalMapInit
  cases mi with
  | expr e =>
    dsimp only
    constructor
    · intro h k
      have hk := h (renameMapKey p k)
      change renameVal p (s.maps mid (renameMapKey p.inverse (renameMapKey p k))) = _ at hk
      rw [renameMapKey_left, mapKeyToVals_rename, ← renameEnv_pushList, m.toEquivState_rename, evalExpr_equivariant] at hk
      exact (renameVal_injective p).mp hk
    · intro h k
      change renameVal p (s.maps mid (renameMapKey p.inverse k)) = _
      rw [h (renameMapKey p.inverse k), m.toEquivState_rename, ← evalExpr_equivariant, renameEnv_pushList,
        ← mapKeyToVals_rename, renameMapKey_right]
  | constRec fields =>
    dsimp only
    constructor
    · intro h k
      have hk := h (renameMapKey p k)
      change renameVal p (s.maps mid (renameMapKey p.inverse (renameMapKey p k))) = _ at hk
      rw [renameMapKey_left, mapKeyToVals_rename, ← renameEnv_pushList, m.toEquivState_rename] at hk
      have hren : Val.fn (fields.map (fun (f, e) => (Val.atom (m.sem.ops.atomVal f),
            evalExpr m.sem.ops (renameState p (m.toEquivState s)) (renameState p (m.toEquivState s))
              (renameEnv p (pushList env (mapKeyToVals k))) e))) =
          renameVal p (Val.fn (fields.map (fun (f, e) => (Val.atom (m.sem.ops.atomVal f),
            evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) (pushList env (mapKeyToVals k)) e)))) := by
        rw [Val.rename_fn, List.map_map]
        congr 1; apply List.map_congr_left
        intro fe _; rcases fe with ⟨f, e⟩
        simp only [Function.comp_def, Val.rename_atom, evalExpr_equivariant]
      rw [hren] at hk
      exact (renameVal_injective p).mp hk
    · intro h k
      change renameVal p (s.maps mid (renameMapKey p.inverse k)) = _
      rw [h (renameMapKey p.inverse k), Val.rename_fn, List.map_map, m.toEquivState_rename]
      congr 1; apply List.map_congr_left
      intro fe _; rcases fe with ⟨f, e⟩
      simp only [Function.comp_def, Val.rename_atom]
      rw [← evalExpr_equivariant, renameEnv_pushList, ← mapKeyToVals_rename, renameMapKey_right]

private theorem evalMapStep_rename (p : GroupPerm sizes) (s t : m.RState) (env : Env sizes A)
    (mid : MapId) (ms : MapStep d FullVar) :
    m.evalMapStep (m.renameFD p s) (m.renameFD p t) (renameEnv p env) mid ms ↔
      m.evalMapStep s t env mid ms := by
  unfold evalMapStep
  cases ms with
  | keep =>
    constructor
    · intro h; funext k
      have hk := congrFun h (renameMapKey p k)
      change renameVal p (t.maps mid (renameMapKey p.inverse (renameMapKey p k))) =
        renameVal p (s.maps mid (renameMapKey p.inverse (renameMapKey p k))) at hk
      rw [renameMapKey_left] at hk
      exact (renameVal_injective p).mp hk
    · intro h; funext k
      change renameVal p (t.maps mid (renameMapKey p.inverse k)) =
        renameVal p (s.maps mid (renameMapKey p.inverse k))
      rw [h]
  | setEntry kes valE =>
    dsimp only
    have hmap : kes.map (evalExpr m.sem.ops (m.toEquivState (m.renameFD p s)) (m.toEquivState (m.renameFD p s)) (renameEnv p env)) =
        (kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)).map (renameVal p) := by
      rw [m.toEquivState_rename, List.map_map]
      exact List.map_congr_left (fun e _ => evalExpr_equivariant p m.sem.ops _ _ env e)
    rw [hmap, m.toEquivState_rename, evalExpr_equivariant]
    constructor
    · rintro ⟨k, hk, hup⟩
      refine ⟨renameMapKey p.inverse k, ?_, fun k' => ?_⟩
      · apply list_map_renameVal_inj p; rw [← mapKeyToVals_rename, renameMapKey_right, hk]
      · have hu := hup (renameMapKey p k')
        change renameVal p (t.maps mid (renameMapKey p.inverse (renameMapKey p k'))) = _ at hu
        rw [renameMapKey_left] at hu
        by_cases he : k' = renameMapKey p.inverse k
        · have he' : renameMapKey p k' = k := by rw [he, renameMapKey_right]
          rw [ite_eq_left_of_eq_true _ _ (eq_true he')] at hu; rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
          exact (renameVal_injective p).mp hu
        · have he' : renameMapKey p k' ≠ k := fun h => he (by rw [← h, renameMapKey_left])
          rw [ite_eq_right_of_eq_false _ _ (eq_false he')] at hu; rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
          change renameVal p (t.maps mid k') = renameVal p (s.maps mid (renameMapKey p.inverse (renameMapKey p k'))) at hu
          rw [renameMapKey_left] at hu
          exact (renameVal_injective p).mp hu
    · rintro ⟨k, hk, hup⟩
      refine ⟨renameMapKey p k, (mapKeyToVals_rename p k).trans (congrArg (List.map (renameVal p)) hk), fun k' => ?_⟩
      change renameVal p (t.maps mid (renameMapKey p.inverse k')) = _
      rw [hup (renameMapKey p.inverse k')]
      by_cases he : k' = renameMapKey p k
      · have he' : renameMapKey p.inverse k' = k := by rw [he, renameMapKey_left]
        rw [ite_eq_left_of_eq_true _ _ (eq_true he'), ite_eq_left_of_eq_true _ _ (eq_true he)]
      · have he' : renameMapKey p.inverse k' ≠ k := fun h => he (by rw [← h, renameMapKey_right])
        rw [ite_eq_right_of_eq_false _ _ (eq_false he'), ite_eq_right_of_eq_false _ _ (eq_false he)]; rfl
  | updateFields kes us pj =>
    dsimp only
    have hmap : kes.map (evalExpr m.sem.ops (m.toEquivState (m.renameFD p s)) (m.toEquivState (m.renameFD p s)) (renameEnv p env)) =
        (kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)).map (renameVal p) := by
      rw [m.toEquivState_rename, List.map_map]
      exact List.map_congr_left (fun e _ => evalExpr_equivariant p m.sem.ops _ _ env e)
    have hus : us.map (fun (f, e) => (f, evalExpr m.sem.ops (m.toEquivState (m.renameFD p s))
          (m.toEquivState (m.renameFD p s)) (renameEnv p env) e)) =
        (us.map (fun (f, e) => (f, evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env e))).map
          (fun fv => (fv.1, renameVal p fv.2)) := by
      rw [m.toEquivState_rename, List.map_map]
      apply List.map_congr_left
      intro fe _; rcases fe with ⟨f, e⟩
      simp only [Function.comp_def, evalExpr_equivariant]
    rw [hmap, hus]
    constructor
    · rintro ⟨k, hk, hup⟩
      refine ⟨renameMapKey p.inverse k, ?_, fun k' => ?_⟩
      · apply list_map_renameVal_inj p; rw [← mapKeyToVals_rename, renameMapKey_right, hk]
      · have hu := hup (renameMapKey p k')
        change renameVal p (t.maps mid (renameMapKey p.inverse (renameMapKey p k'))) = _ at hu
        rw [renameMapKey_left] at hu
        by_cases he : k' = renameMapKey p.inverse k
        · have he' : renameMapKey p k' = k := by rw [he, renameMapKey_right]
          rw [ite_eq_left_of_eq_true _ _ (eq_true he')] at hu; rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
          change renameVal p (t.maps mid k') = applyFieldUpdates m.sem.ops (renameVal p (s.maps mid (renameMapKey p.inverse k))) _ at hu
          rw [applyFieldUpdates_rename] at hu
          exact (renameVal_injective p).mp hu
        · have he' : renameMapKey p k' ≠ k := fun h => he (by rw [← h, renameMapKey_left])
          rw [ite_eq_right_of_eq_false _ _ (eq_false he')] at hu; rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
          change renameVal p (t.maps mid k') = renameVal p (s.maps mid (renameMapKey p.inverse (renameMapKey p k'))) at hu
          rw [renameMapKey_left] at hu
          exact (renameVal_injective p).mp hu
    · rintro ⟨k, hk, hup⟩
      refine ⟨renameMapKey p k, (mapKeyToVals_rename p k).trans (congrArg (List.map (renameVal p)) hk), fun k' => ?_⟩
      change renameVal p (t.maps mid (renameMapKey p.inverse k')) = _
      rw [hup (renameMapKey p.inverse k')]
      by_cases he : k' = renameMapKey p k
      · have he' : renameMapKey p.inverse k' = k := by rw [he, renameMapKey_left]
        rw [ite_eq_left_of_eq_true _ _ (eq_true he'), ite_eq_left_of_eq_true _ _ (eq_true he)]
        change renameVal p (applyFieldUpdates m.sem.ops (s.maps mid k) _) =
          applyFieldUpdates m.sem.ops (renameVal p (s.maps mid (renameMapKey p.inverse (renameMapKey p k)))) _
        rw [renameMapKey_left, applyFieldUpdates_rename]
      · have he' : renameMapKey p.inverse k' ≠ k := fun h => he (by rw [← h, renameMapKey_right])
        rw [ite_eq_right_of_eq_false _ _ (eq_false he'), ite_eq_right_of_eq_false _ _ (eq_false he)]; rfl

private theorem evalMsgAdds_rename (p : GroupPerm sizes) (s : m.RState) (env : Env sizes A)
    (msid : MsgSetId) (recOpt : Option (RecAdd d FullVar)) :
    m.evalMsgAdds (m.renameFD p s) (renameEnv p env) msid recOpt =
      renameVal p (m.evalMsgAdds s env msid recOpt) := by
  cases recOpt with
  | none => rfl
  | some r =>
    unfold evalMsgAdds evalRecAddVal
    change Val.cup (renameVal p (s.msgs msid)) (Val.set [Val.fn (r.fields.map (fun (f, e) =>
        (Val.atom (m.sem.ops.atomVal f), evalExpr m.sem.ops (m.toEquivState (m.renameFD p s))
          (m.toEquivState (m.renameFD p s)) (renameEnv p env) e)))]) =
      renameVal p (Val.cup (s.msgs msid) (Val.set [Val.fn (r.fields.map (fun (f, e) =>
        (Val.atom (m.sem.ops.atomVal f), evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env e)))]))
    rw [m.toEquivState_rename, ← Val.cup_rename]
    congr 1
    rw [Val.rename_set, List.map_singleton, Val.rename_fn, List.map_map]
    congr 1; congr 1; congr 1
    apply List.map_congr_left
    intro fe _; rcases fe with ⟨f, e⟩
    simp only [Function.comp_def, Val.rename_atom, evalExpr_equivariant]

theorem init_rename (p : GroupPerm sizes) (s : m.RState) :
    m.rawConcrete.initial (m.renameFD p s) ↔ m.rawConcrete.initial s := by
  have hdir : ∀ (q : GroupPerm sizes) (x : m.RState),
      m.rawConcrete.initial x → m.rawConcrete.initial (m.renameFD q x) := by
    intro q x ⟨ib, ws, hb, hg, hmi, hmsgs⟩
    refine ⟨ib, ws.map (renameVal q), ?_, ?_, ?_, ?_⟩
    · rw [m.toEquivState_rename, ← renameEnv_empty q]
      exact (evalBounds_equivariant q m.sem.ops (m.toEquivState x) (m.toEquivState x) emptyEnv _ ws).mpr hb
    · rw [m.toEquivState_rename, ← renameEnv_empty q, ← renameEnv_pushList]
      exact (evalForm_equivariant q m.sem.ops (m.toEquivState x) (m.toEquivState x) (pushList emptyEnv ws) _).mpr hg
    · intro mid
      rw [← renameEnv_empty q, ← renameEnv_pushList]
      exact (m.evalMapInit_rename q x (pushList emptyEnv ws) mid _).mpr (hmi mid)
    · intro msid
      change renameVal q (x.msgs msid) = Val.set []
      rw [hmsgs msid, Val.rename_set]; rfl
  constructor
  · intro h
    have h' := hdir p.inverse (m.renameFD p s) h
    rwa [m.renameFD_inverse] at h'
  · exact hdir p s

theorem next_rename_imp (p : GroupPerm sizes) (s t : m.RState) (hv : m.valid s)
    (hn : m.rawConcrete.next s t) : m.rawConcrete.next (m.renameFD p s) (m.renameFD p t) := by
  rcases hn with ⟨b, envOut, hitems, hcore, hmaps, hmsgs⟩
  have hvOps := m.opsValid
  simp only [checkOpsValid, Bool.and_eq_true] at hvOps
  have hbOk := List.all_eq_true.mp hvOps.1.1.1.2 b (m.completeB b)
  unfold checkStepBranchValid at hbOk
  cases hci : checkStepItems m.ops.inv {} (m.ops.stepBranch b).items with
  | none => rw [hci] at hbOk; cases hbOk
  | some _ =>
    refine ⟨b, renameEnv p envOut, ?_, ?_, ?_, ?_⟩
    · rw [← renameEnv_empty p]
      exact m.evalStepItems_rename_imp p s hv (m.factsHold_empty s emptyEnv) hci hitems
    · rw [m.toEquivState_rename, m.toEquivState_rename]
      exact (evalForm_equivariant p m.sem.ops (m.toEquivState s) (m.toEquivState t) envOut _).mpr hcore
    · intro mid
      exact (m.evalMapStep_rename p s t envOut mid _).mpr (hmaps mid)
    · intro msid
      change renameVal p (t.msgs msid) = _
      rw [hmsgs msid, m.evalMsgAdds_rename]

theorem branchHasError_rename_imp (p : GroupPerm sizes) (b : StepB) (s : m.RState)
    (hv : m.valid s) (herr : m.branchHasError b s) :
    m.branchHasError b (m.renameFD p s) := by
  have hvOps := m.opsValid
  simp only [checkOpsValid, Bool.and_eq_true] at hvOps
  have hbOk := List.all_eq_true.mp hvOps.1.1.1.2 b (m.completeB b)
  unfold checkStepBranchValid at hbOk
  cases hci : checkStepItems m.ops.inv {} (m.ops.stepBranch b).items with
  | none => rw [hci] at hbOk; cases hbOk
  | some _ =>
    unfold branchHasError
    rw [← renameEnv_empty p]
    exact m.stepItemsError_rename_imp p s hv (m.factsHold_empty s emptyEnv) hci herr

private theorem evalObsChoices_rename (p : GroupPerm sizes) (s : m.RState) (hv : m.valid s) :
    ∀ {choices : List (KeyedChooseSite d FullVar MsgSetId)} {env : Env sizes A}
      {facts : StepFacts d FullVar MapId MsgSetId} {form : Form d FullVar},
      m.factsHold s env facts →
      checkObsSpecValid m.ops.inv facts choices = true →
      (m.evalObsChoices (m.renameFD p s) (renameEnv p env) choices form ↔ m.evalObsChoices s env choices form)
  | [], env, _, form, _, _ => by
    unfold evalObsChoices
    rw [m.toEquivState_rename]
    exact evalForm_equivariant p m.sem.ops (m.toEquivState s) (m.toEquivState s) env form
  | site :: rest, env, facts, form, hf, hc => by
    simp only [checkObsSpecValid, Bool.and_eq_true] at hc
    unfold evalObsChoices
    rw [m.evalChooseSite_equivariant p s env facts site hv hf hc.1]
    cases hcs : m.evalChooseSite s env site with
    | none => exact Iff.rfl
    | some v =>
      simp only [Option.map_some]
      rw [← renameEnv_push]
      exact evalObsChoices_rename p s hv (m.factsHold_push hf v) hc.2

theorem safe_rename (p : GroupPerm sizes) (s : m.RState) (hv : m.valid s) :
    m.rawConcrete.safe (m.renameFD p s) ↔ m.rawConcrete.safe s := by
  have hvOps := m.opsValid
  simp only [checkOpsValid, Bool.and_eq_true] at hvOps
  have hobsOk := hvOps.1.1.2
  have hobsIff : m.evalObs (m.renameFD p s) m.ops.observation ↔ m.evalObs s m.ops.observation := by
    unfold evalObs
    rw [← renameEnv_empty p]
    exact m.evalObsChoices_rename p s hv (m.factsHold_empty s emptyEnv) hobsOk
  apply and_congr hobsIff
  constructor
  · intro h b herr; exact h b (m.branchHasError_rename_imp p b s hv herr)
  · intro h b herr
    have hv' := m.valid_rename p s hv
    have herr' := m.branchHasError_rename_imp p.inverse b (m.renameFD p s) hv' herr
    rw [m.renameFD_inverse] at herr'
    exact h b herr'

-- Validated concrete system, orbit quotient, and connection back to unrestricted `rawConcrete`.
abbrev ValidState := { st : m.RState // m.valid st }

def renameValid (p : GroupPerm sizes) (s : m.ValidState) : m.ValidState :=
  ⟨m.renameFD p s.val, m.valid_rename p s.val s.property⟩

def Orbit (s t : m.ValidState) : Prop :=
  ∃ p : GroupPerm sizes, m.renameFD p s.val = t.val

def orbits : Setoid m.ValidState where
  r := m.Orbit
  iseqv := {
    refl := fun s => ⟨GroupPerm.identity, m.renameFD_identity s.val⟩
    symm := by
      rintro s t ⟨p, hp⟩
      exact ⟨p.inverse, by rw [← hp, m.renameFD_inverse]⟩
    trans := by
      rintro s t u ⟨p, hp⟩ ⟨q, hq⟩
      exact ⟨p.then q, by rw [m.renameFD_then, hp, hq]⟩ }

def project (s : m.ValidState) : Quotient m.orbits := Quotient.mk m.orbits s

theorem project_rename (p : GroupPerm sizes) (s : m.ValidState) :
    m.project (m.renameValid p s) = m.project s :=
  (Quotient.sound (show m.orbits.r s (m.renameValid p s) from ⟨p, rfl⟩)).symm

def validConcrete : System m.ValidState :=
  ChooseSymPrelude.restrictSystem m.rawConcrete m.valid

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
      refine ⟨m.renameValid p t, m.next_rename_imp p x.val t.val x.property hn, (m.project_rename p t).trans ht⟩
    · rintro ⟨t, hn, ht⟩
      exact ⟨s, t, rfl, hn, ht⟩
  · intro s; rfl

theorem inductive_invariant (st : m.RState) (hr : Reachable m.rawConcrete st) : m.valid st :=
  ChooseSymPrelude.inductive_invariant_of m.initial_valid m.next_valid st hr

theorem reachable_validConcrete_iff (s : m.ValidState) :
    Reachable m.validConcrete s ↔ Reachable m.rawConcrete s.val :=
  ChooseSymPrelude.reachable_restrictSystem_iff m.initial_valid m.next_valid s

theorem raw_safety_iff :
    (∀ st : m.RState, Reachable m.rawConcrete st → m.rawConcrete.safe st) ↔
    (∀ s : m.ValidState, Reachable m.validConcrete s → m.validConcrete.safe s) :=
  ChooseSymPrelude.raw_safety_restrictSystem_iff m.initial_valid m.next_valid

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
  intro good
  apply bad
  rw [← he]
  exact (m.certificate.observe s).mp good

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
    m.project s = m.project t ↔ m.Orbit s t := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound (show m.orbits.r s t from h)

def rawConstrained : ConstrainedSystem m.RState where
  toSystem := m.rawConcrete
  initSafe s := m.evalObs s m.ops.initObservation
  constraint s := m.evalObs s m.ops.constraintTest
  actionConstraint s t := evalForm m.sem.ops (m.toEquivState s) (m.toEquivState t) emptyEnv m.ops.actionConstraintForm
  actionSafe s t := evalForm m.sem.ops (m.toEquivState s) (m.toEquivState t) emptyEnv m.ops.actionObsForm

theorem initSafe_rename (p : GroupPerm sizes) (s : m.RState) (hv : m.valid s) :
    m.rawConstrained.initSafe (m.renameFD p s) ↔ m.rawConstrained.initSafe s := by
  have hvOps := m.opsValid
  simp only [checkOpsValid, Bool.and_eq_true] at hvOps
  unfold rawConstrained evalObs
  dsimp only
  rw [← renameEnv_empty p]
  exact m.evalObsChoices_rename p s hv (m.factsHold_empty s emptyEnv) hvOps.1.2

theorem constraint_rename (p : GroupPerm sizes) (s : m.RState) (hv : m.valid s) :
    m.rawConstrained.constraint (m.renameFD p s) ↔ m.rawConstrained.constraint s := by
  have hvOps := m.opsValid
  simp only [checkOpsValid, Bool.and_eq_true] at hvOps
  unfold rawConstrained evalObs
  dsimp only
  rw [← renameEnv_empty p]
  exact m.evalObsChoices_rename p s hv (m.factsHold_empty s emptyEnv) hvOps.2

theorem actionConstraint_rename (p : GroupPerm sizes) (s t : m.RState) :
    m.rawConstrained.actionConstraint (m.renameFD p s) (m.renameFD p t) ↔
      m.rawConstrained.actionConstraint s t := by
  unfold rawConstrained; dsimp only
  rw [m.toEquivState_rename, m.toEquivState_rename, ← renameEnv_empty p]
  exact evalForm_equivariant p m.sem.ops (m.toEquivState s) (m.toEquivState t) emptyEnv m.ops.actionConstraintForm

theorem actionSafe_rename (p : GroupPerm sizes) (s t : m.RState) :
    m.rawConstrained.actionSafe (m.renameFD p s) (m.renameFD p t) ↔
      m.rawConstrained.actionSafe s t := by
  unfold rawConstrained; dsimp only
  rw [m.toEquivState_rename, m.toEquivState_rename, ← renameEnv_empty p]
  exact evalForm_equivariant p m.sem.ops (m.toEquivState s) (m.toEquivState t) emptyEnv m.ops.actionObsForm

def validConstrained : ConstrainedSystem m.ValidState :=
  ChooseSymPrelude.restrictConstrained m.rawConstrained m.valid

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
      have hnext : m.validConcrete.next (m.renameValid p x) t := m.next_rename_imp p x.val y.val x.property hxy
      have hact : m.validConstrained.actionConstraint (m.renameValid p x) t :=
        (m.actionConstraint_rename p x.val y.val).mpr hac
      have hpt : m.project t = a := (m.project_rename p y).trans hy
      have hct : m.validConstrained.constraint t := by
        change m.constrainedReduced.constraint (m.project t)
        rw [hpt]; exact hc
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
      have hnext : m.validConcrete.next (m.renameValid p x) t := m.next_rename_imp p x.val y.val x.property hxy
      have hpt : m.project t = a := (m.project_rename p y).trans hy
      have has := h t hnext hpt
      exact (m.actionSafe_rename p x.val y.val).mp has
    · intro h t hst hpt
      exact h ⟨s, t, rfl, hst, hpt⟩ s t rfl hpt hst

theorem admitted_validConstrained_iff (s : m.ValidState) :
    AdmittedReachable m.validConstrained s ↔ AdmittedReachable m.rawConstrained s.val :=
  ChooseSymPrelude.admitted_restrictConstrained_iff m.initial_valid m.next_valid s

theorem raw_constrained_safety_iff :
    ConstrainedSafe m.rawConstrained ↔ ConstrainedSafe m.validConstrained :=
  ChooseSymPrelude.raw_constrained_safety_restrictConstrained_iff m.initial_valid m.next_valid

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
  (ChooseSymPrelude.admitted_deadlock_restrict_iff m.initial_valid m.next_valid).trans
    (constrained_deadlock_iff m.constrained_certificate)

end Model
end
end TlxOptimization.KeyedChooseEquivRule


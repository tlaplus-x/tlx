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

/-! ### Section 1: Set-element helpers & order-dependent projected CHOOSE -/

private theorem iff_of_rename_imp {d : Nat} {sizes : Fin d → Nat} {α : Type}
    (act : GroupPerm sizes → α → α) (hinv : ∀ p x, act p.inverse (act p x) = x)
    (P : α → Prop) (himp : ∀ p x, P x → P (act p x)) (p : GroupPerm sizes) (x : α) :
    P (act p x) ↔ P x :=
  ⟨fun h => hinv p x ▸ himp p.inverse _ h, himp p x⟩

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
    exact ⟨fun h => (by cases h), fun hns => False.elim (by rw [← hvo] at hns; exact hns trivial)⟩
  | _ =>
    rw [hr] at hvo
    exact ⟨fun _ hs => by rw [← hvo] at hs; exact hs, fun _ => rfl⟩

theorem mem_setElemList_iff {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    {v : Val sizes A} {xs : List (Val sizes A)} (h : setElemList v = some xs) (x : Val sizes A) :
    x ∈ xs ↔ Val.mem x v := by
  unfold setElemList at h
  have hvo := valOut_eq v
  cases hr : valOut v with
  | set rs =>
    rw [hr] at h hvo
    injection h with hxs; subst hxs; rw [← hvo]
    exact List.mem_map
  | _ => rw [hr] at h; cases h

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
    rw [(setElemList_eq_none_iff _).mpr (fun h => hns ((Val.isSet_rename p sv).mp h))]; rfl
  | some xs =>
    have his : Val.isSet sv := Classical.byContradiction fun hns => by
      have := (setElemList_eq_none_iff sv).mpr hns; rw [hs] at this; cases this
    cases hs' : setElemList (renameVal p sv) with
    | none => exact absurd ((Val.isSet_rename p sv).mpr his) ((setElemList_eq_none_iff _).mp hs')
    | some xs' =>
      dsimp only []
      let cands := xs.filter (fun m => @decide (P m) (Classical.propDecidable _))
      let cands' := xs'.filter (fun m => @decide (P' m) (Classical.propDecidable _))
      have hback : ∀ w', w' ∈ cands' → Val.mem (renameVal p.inverse w') sv ∧ P (renameVal p.inverse w') := by
        intro w' hw'
        have hm' := List.mem_filter.mp hw'
        exact ⟨(Val.mem_rename_inv p w' sv).mpr ((mem_setElemList_iff hs' w').mp hm'.1),
          (hP (renameVal p.inverse w')).mp (by rw [renameVal_right]; exact of_decide_eq_true hm'.2)⟩
      change (match ChooseSymPrelude.chooseMinBy (fun m => valRank (valOut m)) cands' with
        | none => none | some w => some (Val.apply w (Val.atom fieldAtom))) =
        (match ChooseSymPrelude.chooseMinBy (fun m => valRank (valOut m)) cands with
        | none => none | some w => some (Val.apply w (Val.atom fieldAtom))).map (renameVal p)
      cases hc : ChooseSymPrelude.chooseMinBy (fun m => valRank (valOut m)) cands with
      | none =>
        have hnil : cands = [] := (ChooseSymPrelude.chooseMinBy_eq_none _ _).mp hc
        have hnil' : cands' = [] := List.eq_nil_iff_forall_not_mem.mpr fun w' hw' => by
          rcases hback w' hw' with ⟨hv0, hp0⟩
          have hin : renameVal p.inverse w' ∈ cands :=
            List.mem_filter.mpr ⟨(mem_setElemList_iff hs _).mpr hv0, decide_eq_true hp0⟩
          rw [hnil] at hin; exact List.not_mem_nil hin
        rw [(ChooseSymPrelude.chooseMinBy_eq_none _ _).mpr hnil']; rfl
      | some w =>
        have hw_mem := List.mem_filter.mp (ChooseSymPrelude.chooseMinBy_mem _ hc)
        have hvw : Val.mem w sv := (mem_setElemList_iff hs w).mp hw_mem.1
        have hpw : P w := of_decide_eq_true hw_mem.2
        cases hc' : ChooseSymPrelude.chooseMinBy (fun m => valRank (valOut m)) cands' with
        | none =>
          have hnil' := (ChooseSymPrelude.chooseMinBy_eq_none _ _).mp hc'
          have hin : renameVal p w ∈ cands' := List.mem_filter.mpr
            ⟨(mem_setElemList_iff hs' _).mpr ((Val.mem_rename p w sv).mpr hvw),
             decide_eq_true ((hP w).mpr hpw)⟩
          rw [hnil'] at hin; exact False.elim (List.not_mem_nil hin)
        | some w' =>
          rcases hback w' (ChooseSymPrelude.chooseMinBy_mem _ hc') with ⟨hvw0, hpw0⟩
          simp only [Option.map_some]; congr 1
          have hren := Val.apply_rename p (renameVal p.inverse w') (Val.atom fieldAtom)
          rw [renameVal_right, Val.rename_atom] at hren
          rw [hren, hagree _ w hvw0 hpw0 hvw hpw]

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

theorem getField_rename_atom_iff {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (ops : AtomOps A) (v : Val sizes A) (fid a : Nat) :
    getField ops (renameVal p v) fid = Val.atom (ops.atomVal a) ↔
      getField ops v fid = Val.atom (ops.atomVal a) := by
  rw [getField_rename]
  exact ⟨fun h => (renameVal_injective p).mp h, fun h => by rw [h]; rfl⟩

theorem getField_rename_inv_atom {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (ops : AtomOps A) (v : Val sizes A) (fid a : Nat)
    (h : getField ops v fid = Val.atom (ops.atomVal a)) :
    getField ops (renameVal p.inverse v) fid = Val.atom (ops.atomVal a) := by
  have h1 := (getField_rename_atom_iff p ops (renameVal p.inverse v) fid a).mp
  rw [renameVal_right] at h1
  exact h1 h

theorem getFields_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (ops : AtomOps A) (v : Val sizes A) (fids : List Nat) :
    getFields ops (renameVal p v) fids = (getFields ops v fids).map (renameVal p) := by
  unfold getFields
  rw [List.map_map]
  exact List.map_congr_left fun fid _ => getField_rename p ops v fid

def hasRecordFields {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (v : Val sizes A) (fids : List Nat) : Prop :=
  Val.isSingleValuedFn v ∧ ∀ f ∈ fids, ∃ w, Val.mapsTo v (Val.atom (ops.atomVal f)) w

theorem hasRecordFields_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (ops : AtomOps A) (v : Val sizes A) (fids : List Nat) :
    hasRecordFields ops (renameVal p v) fids ↔ hasRecordFields ops v fids :=
  iff_of_rename_imp renameVal renameVal_inverse (fun x => hasRecordFields ops x fids)
    (fun q x ⟨hfn, hfs⟩ => ⟨(Val.isSingleValuedFn_rename q x).mpr hfn, fun f hf => by
      rcases hfs f hf with ⟨w, hw⟩
      exact ⟨renameVal q w, by simpa only [Val.rename_atom] using (Val.mapsTo_rename q x (Val.atom (ops.atomVal f)) w).mpr hw⟩⟩)
    p v

private theorem nodup_fst_unique {α β : Type} :
    ∀ {ps : List (α × β)} {k : α} {v1 v2 : β},
      (ps.map Prod.fst).Nodup → (k, v1) ∈ ps → (k, v2) ∈ ps → v1 = v2
  | [], _, _, _, _, h1, _ => nomatch h1
  | (_, _) :: _, _, _, _, hnd, h1, h2 => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with he1 | ht1 <;> rcases List.mem_cons.mp h2 with he2 | ht2
    · injection he1 with _ hb1; injection he2 with _ hb2; rw [hb1, hb2]
    · injection he1 with ha _; subst ha; exact absurd (List.mem_map.mpr ⟨(_, _), ht2, rfl⟩) hnd.1
    · injection he2 with ha _; subst ha; exact absurd (List.mem_map.mpr ⟨(_, _), ht1, rfl⟩) hnd.1
    · exact nodup_fst_unique hnd.2 ht1 ht2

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
  rw [Val.fnLookup_unique hm hu]; rfl

theorem hasRecordFields_recLit {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (hinj : ∀ i j, ops.atomVal i = ops.atomVal j → i = j)
    (ps : List (Nat × Val sizes A)) (hnd : (ps.map Prod.fst).Nodup) :
    hasRecordFields ops (Val.fn (ps.map (fun kv => (Val.atom (ops.atomVal kv.1), kv.2)))) (ps.map Prod.fst) := by
  let qps : List (Val sizes A × Val sizes A) := ps.map (fun kv => (Val.atom (ops.atomVal kv.1), kv.2))
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · intro k w1 w2 h1 h2
    rcases List.mem_map.mp ((Val.mapsTo_fn_iff qps k w1).mp h1) with ⟨⟨f1, v1⟩, hm1, heq1⟩
    rcases List.mem_map.mp ((Val.mapsTo_fn_iff qps k w2).mp h2) with ⟨⟨f2, v2⟩, hm2, heq2⟩
    injection heq1 with hk1 hv1; injection heq2 with hk2 hv2
    have hff : f1 = f2 := hinj f1 f2 (Val.atom_inj (hk1.trans hk2.symm))
    subst hff; subst hv1; subst hv2
    exact nodup_fst_unique hnd hm1 hm2
  · intro f hf
    rcases List.mem_map.mp hf with ⟨⟨f', v'⟩, hm, heq⟩
    dsimp only at heq; subst heq
    exact ⟨v', (Val.mapsTo_fn_iff qps _ _).mpr (List.mem_map_of_mem hm)⟩

theorem hasRecordFields_update {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) {r : Val sizes A} {fids : List Nat}
    (hr : hasRecordFields ops r fids) (f : Nat) (newV : Val sizes A) :
    hasRecordFields ops (Val.update r (Val.atom (ops.atomVal f)) newV) fids := by
  have hfn : Val.isFn r := hr.1.1
  refine ⟨⟨Val.isFn_update hfn _ _, ?_⟩, ?_⟩
  · intro k w1 w2 h1 h2
    rw [Val.mapsTo_update_iff hfn] at h1 h2
    rcases h1 with ⟨rfl, rfl, _⟩ | ⟨hne, hm1⟩
    · rcases h2 with ⟨_, rfl, _⟩ | ⟨hne2, _⟩
      · rfl
      · exact absurd rfl hne2
    · rcases h2 with ⟨rfl, _, _⟩ | ⟨_, hm2⟩
      · exact absurd rfl hne
      · exact hr.1.2 k w1 w2 hm1 hm2
  · intro fid hfid
    rcases hr.2 fid hfid with ⟨old, hold⟩
    by_cases hEq : Val.atom (sizes := sizes) (ops.atomVal fid) = Val.atom (ops.atomVal f)
    · exact ⟨newV, (Val.mapsTo_update_iff hfn _ _ _ _).mpr (Or.inl ⟨hEq, rfl, old, hEq ▸ hold⟩)⟩
    · exact ⟨old, (Val.mapsTo_update_iff hfn _ _ _ _).mpr (Or.inr ⟨hEq, hold⟩)⟩

theorem getField_update_eq {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) {r : Val sizes A} {fids : List Nat}
    (hr : hasRecordFields ops r fids) {f : Nat} (hf : f ∈ fids) (newV : Val sizes A) :
    getField ops (Val.update r (Val.atom (ops.atomVal f)) newV) f = newV := by
  unfold getField Val.apply
  have hfn := hr.1.1
  rcases hr.2 f hf with ⟨old, hold⟩
  have hm : Val.mapsTo (Val.update r (Val.atom (ops.atomVal f)) newV) (Val.atom (ops.atomVal f)) newV :=
    (Val.mapsTo_update_iff hfn _ _ _ _).mpr (Or.inl ⟨rfl, rfl, old, hold⟩)
  have hu : ∀ w, Val.mapsTo (Val.update r (Val.atom (ops.atomVal f)) newV) (Val.atom (ops.atomVal f)) w → w = newV := fun w hw => by
    rcases (Val.mapsTo_update_iff hfn _ _ _ _).mp hw with ⟨_, rfl, _⟩ | ⟨hne, _⟩
    · rfl
    · exact absurd rfl hne
  rw [Val.fnLookup_unique hm hu]; rfl

theorem getField_update_ne {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (hinj : ∀ i j, ops.atomVal i = ops.atomVal j → i = j)
    {r : Val sizes A} (hfn : Val.isFn r) {f f' : Nat} (hne : f' ≠ f) (newV : Val sizes A) :
    getField ops (Val.update r (Val.atom (ops.atomVal f)) newV) f' = getField ops r f' := by
  have hat_ne : Val.atom (sizes := sizes) (ops.atomVal f') ≠ Val.atom (ops.atomVal f) :=
    fun h => hne (hinj f' f (Val.atom_inj h))
  have hmt : ∀ w, Val.mapsTo (Val.update r (Val.atom (ops.atomVal f)) newV) (Val.atom (ops.atomVal f')) w ↔
      Val.mapsTo r (Val.atom (ops.atomVal f')) w := fun w => by
    rw [Val.mapsTo_update_iff hfn]
    exact ⟨fun | Or.inl ⟨he, _, _⟩ => absurd he hat_ne | Or.inr ⟨_, hm⟩ => hm, fun hm => Or.inr ⟨hat_ne, hm⟩⟩
  unfold getField Val.apply
  by_cases hex : ∃ v, Val.mapsTo r (Val.atom (ops.atomVal f')) v ∧ ∀ w, Val.mapsTo r (Val.atom (ops.atomVal f')) w → w = v
  · rcases hex with ⟨v, hv, hu⟩
    rw [Val.fnLookup_unique ((hmt v).mpr hv) (fun w hw => hu w ((hmt w).mp hw)), Val.fnLookup_unique hv hu]
  · have hex' : ¬ ∃ v, Val.mapsTo (Val.update r (Val.atom (ops.atomVal f)) newV) (Val.atom (ops.atomVal f')) v ∧
        ∀ w, Val.mapsTo (Val.update r (Val.atom (ops.atomVal f)) newV) (Val.atom (ops.atomVal f')) w → w = v :=
      fun ⟨v, hv, hu⟩ => hex ⟨v, (hmt v).mp hv, fun w hw => hu w ((hmt w).mpr hw)⟩
    unfold Val.fnLookup; simp only [hex, hex', ↓reduceDIte]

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
    rw [Val.rename_atom] at hu; rw [hu]
    exact applyFieldUpdates_rename p ops _ rest

theorem hasRecordFields_applyFieldUpdates {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) {fids : List Nat} :
    ∀ {r : Val sizes A} (us : List (Nat × Val sizes A)),
      hasRecordFields ops r fids → hasRecordFields ops (applyFieldUpdates ops r us) fids
  | _, [], hr => hr
  | _, (f, v) :: rest, hr => hasRecordFields_applyFieldUpdates ops rest (hasRecordFields_update ops hr f v)

theorem getField_applyFieldUpdates_not_mem {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (hinj : ∀ i j, ops.atomVal i = ops.atomVal j → i = j) {fids : List Nat} :
    ∀ {r : Val sizes A} (us : List (Nat × Val sizes A)) {f' : Nat},
      hasRecordFields ops r fids → f' ∉ us.map Prod.fst →
      getField ops (applyFieldUpdates ops r us) f' = getField ops r f'
  | _, [], _, _, _ => rfl
  | _, (f, v) :: rest, _, hr, hnm => by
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
  | _, (f0, v0) :: rest, _, v, hr, hnd, hf, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [applyFieldUpdates]
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hf0 hv0; subst hf0; subst hv0
      rw [getField_applyFieldUpdates_not_mem ops hinj rest (hasRecordFields_update ops hr _ v) hnd.1]
      exact getField_update_eq ops hr hf v
    · exact getField_applyFieldUpdates_mem ops hinj rest (hasRecordFields_update ops hr f0 v0) hnd.2 hf htail

private theorem getField_err {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (f : Nat) : getField ops (Val.err (sizes := sizes) (A := A)) f = Val.err := by
  unfold getField Val.apply Val.fnLookup
  split
  · rename_i hex; exact False.elim (Classical.choose_spec hex).1
  · rfl

private theorem applyFieldUpdates_mapsTo_of_not_mem {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (hinj : ∀ i j, ops.atomVal i = ops.atomVal j → i = j)
    {gf : Nat} {v : Val sizes A} :
    ∀ (r : Val sizes A) (l : List (Nat × Val sizes A)),
      gf ∉ l.map Prod.fst →
      (∀ w, Val.mapsTo r (Val.atom (ops.atomVal gf)) w → w = v) →
      ∀ w, Val.mapsTo (applyFieldUpdates ops r l) (Val.atom (ops.atomVal gf)) w → w = v
  | _, [], _, h, w, hw => h w hw
  | r, (f1, v1) :: rest, hnm, h, w, hw => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnm
    refine applyFieldUpdates_mapsTo_of_not_mem ops hinj _ rest hnm.2 (fun u hu => ?_) w hw
    have hne : Val.atom (sizes := sizes) (ops.atomVal gf) ≠ Val.atom (ops.atomVal f1) :=
      fun hx => hnm.1 (hinj gf f1 (Val.atom_inj hx))
    by_cases hfn : Val.isFn r
    · rcases (Val.mapsTo_update_iff hfn _ _ _ _).mp hu with ⟨he, _, _⟩ | ⟨_, hm⟩
      · exact absurd he hne
      · exact h u hm
    · rw [Val.update_not_isFn hfn] at hu; exact False.elim hu

private theorem applyFieldUpdates_getField_mem_ne_atom {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (hinj : ∀ i j, ops.atomVal i = ops.atomVal j → i = j)
    {gf a b : Nat} (hne : a ≠ b) :
    ∀ (r : Val sizes A) (l : List (Nat × Val sizes A)),
      (l.map Prod.fst).Nodup → (gf, Val.atom (ops.atomVal a)) ∈ l →
      getField ops (applyFieldUpdates ops r l) gf ≠ Val.atom (ops.atomVal b)
  | _, [], _, hm => nomatch hm
  | r, (f0, v0) :: tl, hnd, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [applyFieldUpdates]
    rcases List.mem_cons.mp hm with heq | htl
    · injection heq with hf0 hv0; subst hf0; subst hv0
      have hstep1 : ∀ w, Val.mapsTo (Val.update r (Val.atom (ops.atomVal gf)) (Val.atom (ops.atomVal a)))
          (Val.atom (ops.atomVal gf)) w → w = Val.atom (ops.atomVal a) := fun w hw => by
        by_cases hfn : Val.isFn r
        · rcases (Val.mapsTo_update_iff hfn _ _ _ _).mp hw with ⟨_, rfl, _⟩ | ⟨hneq, _⟩
          · rfl
          · exact absurd rfl hneq
        · rw [Val.update_not_isFn hfn] at hw; exact False.elim hw
      have hall := applyFieldUpdates_mapsTo_of_not_mem ops hinj _ tl hnd.1 hstep1
      intro hbad
      unfold getField Val.apply Val.fnLookup at hbad
      split at hbad
      · rename_i hex
        simp only [Option.getD_some] at hbad
        rw [hall _ (Classical.choose_spec hex).1] at hbad
        exact hne (hinj a b (Val.atom_inj hbad))
      · exact Val.err_ne_atom _ hbad
    · exact applyFieldUpdates_getField_mem_ne_atom ops hinj hne _ tl hnd.2 htl

private theorem applyFieldUpdates_getField_not_mem_eq_atom {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (ops : AtomOps A) (hinj : ∀ i j, ops.atomVal i = ops.atomVal j → i = j) {gf a : Nat} :
    ∀ (r : Val sizes A) (l : List (Nat × Val sizes A)),
      gf ∉ l.map Prod.fst →
      getField ops (applyFieldUpdates ops r l) gf = Val.atom (ops.atomVal a) →
      getField ops r gf = Val.atom (ops.atomVal a)
  | _, [], _, h => h
  | r, (f1, v1) :: tl, hnm, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnm
    have hstep := applyFieldUpdates_getField_not_mem_eq_atom ops hinj _ tl hnm.2 h
    by_cases hfn : Val.isFn r
    · rwa [getField_update_ne ops hinj hfn hnm.1] at hstep
    · rw [Val.update_not_isFn hfn, getField_err] at hstep
      exact absurd hstep (Val.err_ne_atom _)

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

private theorem renameMaskKey_left {d : Nat} {sizes : Fin d → Nat} {mask : GroupMask d}
    (p : GroupPerm sizes) (k : MaskKey sizes mask) :
    renameMaskKey p.inverse (renameMaskKey p k) = k :=
  Subtype.ext (p.left k.val)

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
  | _ :: _, (k, ks) => Prod.ext (renameMaskKey_left p k) (renameMapKey_left p ks)

theorem renameMapKey_right {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes)
    {ms : List (GroupMask d)} (k : MapKey sizes ms) :
    renameMapKey p (renameMapKey p.inverse k) = k :=
  renameMapKey_left p.inverse k

private theorem renameMapKey_eq_iff {d : Nat} {sizes : Fin d → Nat} (p : GroupPerm sizes)
    {ms : List (GroupMask d)} (k' k : MapKey sizes ms) :
    k' = renameMapKey p k ↔ renameMapKey p.inverse k' = k :=
  ⟨fun h => by rw [h, renameMapKey_left], fun h => by rw [← h, renameMapKey_right]⟩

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
      refine ⟨renameMaskKey p k, mem_maskKeys _, Prod.ext rfl ?_⟩
      dsimp only; rw [buildNestedMap_rename p ms]
      congr 1; funext ks; simp only [renameMapKey, renameMaskKey_left]
    · rintro ⟨k, _, rfl⟩
      refine ⟨renameMaskKey p.inverse k, mem_maskKeys _,
        Prod.ext (by change Val.key (A := A) (p.toFun (p.invFun k.val)) = _; rw [p.right]) (by rw [buildNestedMap_rename p ms]; rfl)⟩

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
    change Val.apply (evalExpr ops sE tE env2 (shiftSimple delta f)) (evalExpr ops sE tE env2 (shiftSimple delta a)) =
      Val.apply (evalExpr ops sE tE env1 f) (evalExpr ops sE tE env1 a)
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

theorem not_mem_of_lookupFieldExpr_none {d : Nat} {V : Type} {fields : List (Nat × Expr d V)} {fid : Nat}
    (h : lookupFieldExpr fields fid = none) : fid ∉ fields.map Prod.fst := by
  intro hm
  rcases List.mem_map.mp hm with ⟨⟨f0, e0⟩, hm0, hf0⟩
  dsimp only at hf0; subst hf0
  unfold lookupFieldExpr at h
  cases hf : fields.find? (fun kv => kv.1 == f0) with
  | some _ => rw [hf] at h; cases h
  | none =>
    have hall := List.find?_eq_none.mp hf (f0, e0) hm0
    simp only [beq_self_eq_true, not_true_eq_false] at hall

theorem lookupFieldExpr_atom_eq_true {d : Nat} {V : Type} {fields : List (Nat × Expr d V)} {fid b : Nat}
    (h : (match lookupFieldExpr fields fid with | some (.atom a) => a == b | _ => false) = true) :
    lookupFieldExpr fields fid = some (.atom b) := by
  cases hl : lookupFieldExpr fields fid with
  | none => rw [hl] at h; cases h
  | some e =>
    rw [hl] at h
    cases e with
    | atom a => simp only [beq_iff_eq] at h; subst h; rfl
    | _ => cases h

theorem lookupFieldExpr_atom_bne_true {d : Nat} {V : Type} {fields : List (Nat × Expr d V)} {fid b : Nat}
    (h : (match lookupFieldExpr fields fid with | some (.atom a) => a != b | _ => false) = true) :
    ∃ a, lookupFieldExpr fields fid = some (.atom a) ∧ a ≠ b := by
  cases hl : lookupFieldExpr fields fid with
  | none => rw [hl] at h; cases h
  | some e =>
    rw [hl] at h
    cases e with
    | atom a => exact ⟨a, rfl, by simp only [bne_iff_ne] at h; exact h⟩
    | _ => cases h

theorem lookupFieldExpr_exprEqSimple_true {d : Nat} {V : Type} [DecidableEq V]
    {fields : List (Nat × Expr d V)} {fid : Nat} {target : Expr d V}
    (h : (match lookupFieldExpr fields fid with | some e => exprEqSimple e target | none => false) = true) :
    lookupFieldExpr fields fid = some target := by
  cases hl : lookupFieldExpr fields fid with
  | none => rw [hl] at h; cases h
  | some e => rw [hl] at h; rw [exprEqSimple_sound h]

private theorem list_mapM_option_map {α β γ : Type} (f : α → Option β) (g : β → γ) (h : α → γ)
    (hstep : ∀ a b, f a = some b → g b = h a) :
    ∀ {xs : List α} {out : List β}, xs.mapM f = some out → out.map g = xs.map h
  | [], _, hm => by simp only [List.mapM_nil, pure, Option.some.injEq] at hm; subst hm; rfl
  | a :: xs, _, hm => by
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases hf : f a with
    | none => rw [hf] at hm; cases hm
    | some b =>
      rw [hf] at hm
      cases hr : xs.mapM f with
      | none => rw [hr] at hm; cases hm
      | some rest =>
        rw [hr] at hm; injection hm with hout; subst hout
        exact congr (congrArg List.cons (hstep a b hf)) (list_mapM_option_map f g h hstep hr)

private theorem mapKeyToVals_length {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] :
    ∀ {ms : List (GroupMask d)} (k : MapKey sizes ms), (mapKeyToVals (A := A) k).length = ms.length
  | [], () => rfl
  | _ :: _, (_, ks) => by simp only [mapKeyToVals, List.length_cons, mapKeyToVals_length ks]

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
    | some a => exact not_congr (getField_rename_atom_iff p m.sem.ops v f a)

private theorem list_map_renameVal_inj (p : GroupPerm sizes) :
    ∀ {xs ys : List (Val sizes A)}, xs.map (renameVal p) = ys.map (renameVal p) → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact congr (congrArg List.cons ((renameVal_injective p).mp h.1)) (list_map_renameVal_inj p h.2)

private theorem evalExpr_map_rename (p : GroupPerm sizes) (s : m.RState) (env : Env sizes A) (es : List (Expr d FullVar)) :
    es.map (evalExpr m.sem.ops (m.toEquivState (m.renameFD p s)) (m.toEquivState (m.renameFD p s)) (renameEnv p env)) =
      (es.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)).map (renameVal p) := by
  rw [m.toEquivState_rename, List.map_map]
  exact List.map_congr_left fun e _ => evalExpr_equivariant p m.sem.ops _ _ env e

theorem valid_rename (p : GroupPerm sizes) (s : m.RState) (hv : m.valid s) :
    m.valid (m.renameFD p s) := by
  rcases hv with ⟨hset, hsrc, hos, hpm, hdr⟩
  refine ⟨fun msid => (Val.isSet_rename p _).mpr (hset msid), ?_, ?_, ?_, ?_⟩
  · intro src hsrc_mem m1 m2 hm1 hm2 ht1 ht2 hkeq
    have hka : getFields m.sem.ops (renameVal p.inverse m1) src.keyFields =
        getFields m.sem.ops (renameVal p.inverse m2) src.keyFields := by
      apply list_map_renameVal_inj p
      rw [← getFields_rename, ← getFields_rename, renameVal_right, renameVal_right]; exact hkeq
    have hve := hsrc src hsrc_mem _ _ ((Val.mem_rename_inv p _ _).mpr hm1) ((Val.mem_rename_inv p _ _).mpr hm2)
      (getField_rename_inv_atom p m.sem.ops m1 _ _ ht1) (getField_rename_inv_atom p m.sem.ops m2 _ _ ht2) hka
    have := congrArg (renameVal p) hve
    rwa [← getField_rename, ← getField_rename, renameVal_right, renameVal_right] at this
  · intro os hos_mem src hsrc_at k hfresh msg hm htag hkeq
    have hfresh0 : m.entryVal (s.maps os.mapId (renameMapKey p.inverse k)) os.guardField =
        Val.atom (m.sem.ops.atomVal os.freshAtom) :=
      (renameVal_injective p).mp (by rw [← m.entryVal_rename]; exact hfresh)
    have hk0 : getFields m.sem.ops (renameVal p.inverse msg) src.keyFields =
        os.keyMatch.map (m.evalKeySlot (mapKeyToVals (renameMapKey p.inverse k))) := by
      apply list_map_renameVal_inj p
      rw [← getFields_rename, renameVal_right, hkeq, List.map_map]
      exact List.map_congr_left fun ks _ => by
        dsimp only [Function.comp_def]; rw [← m.evalKeySlot_rename, ← mapKeyToVals_rename, renameMapKey_right]
    exact hos os hos_mem src hsrc_at _ hfresh0 _ ((Val.mem_rename_inv p _ _).mpr hm)
      (getField_rename_inv_atom p m.sem.ops msg _ _ htag) hk0
  · intro pm hpm_mem src hsrc_at
    rcases hpm pm hpm_mem src hsrc_at with ⟨hrf, hwit⟩
    refine ⟨fun k => (hasRecordFields_rename p m.sem.ops _ _).mpr (hrf _), fun k hact => ?_⟩
    have hact0 : getField m.sem.ops (s.maps pm.mapId (renameMapKey p.inverse k)) pm.activeField ≠
        Val.atom (m.sem.ops.atomVal pm.sentinelAtom) :=
      fun he => hact ((getField_rename_atom_iff p m.sem.ops _ _ _).mpr he)
    rcases hwit (renameMapKey p.inverse k) hact0 with ⟨w, hw, hwt, hwk, hwv⟩
    refine ⟨renameVal p w, (Val.mem_rename p w _).mpr hw,
      (getField_rename_atom_iff p m.sem.ops w _ _).mpr hwt, ?_, ?_⟩
    · rw [getFields_rename, hwk, List.map_map]
      exact List.map_congr_left fun b _ => by
        change renameVal p (m.evalMapKeyBinding _ _ b) = m.evalMapKeyBinding (mapKeyToVals k) (renameVal p _) b
        rw [← m.evalMapKeyBinding_rename, ← mapKeyToVals_rename, renameMapKey_right]
    · change getField m.sem.ops (renameVal p w) src.valField = getField m.sem.ops (renameVal p _) pm.valField
      rw [getField_rename, getField_rename, hwv]
  · intro dr hdr_mem src hsrc_at msg hm htag hact
    have ha0 : m.isActiveEntry (renameVal p.inverse msg) dr.activeField dr.sentinelAtom :=
      (m.isActiveEntry_rename p _ _ _).mp (by rw [renameVal_right]; exact hact)
    rcases hdr dr hdr_mem src hsrc_at _ ((Val.mem_rename_inv p _ _).mpr hm)
      (getField_rename_inv_atom p m.sem.ops msg _ _ htag) ha0 with ⟨w, hw, hwt, hwk, hwv⟩
    refine ⟨renameVal p w, (Val.mem_rename p w _).mpr hw,
      (getField_rename_atom_iff p m.sem.ops w _ _).mpr hwt,
      by rw [getFields_rename, hwk, ← getFields_rename, renameVal_right],
      by rw [getField_rename, hwv, ← getField_rename, renameVal_right]⟩

/-! ### Section 10: Concrete Semantics & Equivariance of ChooseSite and StepItems -/

def sitePred (s : m.RState) (env : Env sizes A) (site : KeyedChooseSite d FullVar MsgSetId)
    (msg : Val sizes A) : Prop :=
  getField m.sem.ops msg site.tagField = Val.atom (m.sem.ops.atomVal site.tagAtom) ∧
  getFields m.sem.ops msg site.keyFields = site.keyExprs.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) ∧
  (match site.activeFieldNeq with
   | some (af, sa) => getField m.sem.ops msg af ≠ Val.atom (m.sem.ops.atomVal sa)
   | none => True) ∧
  evalForm m.sem.ops (m.toEquivState s) (m.toEquivState s) (push env msg) site.extraPred

private theorem renameEnv_inverse {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (e : Env sizes A) : renameEnv p.inverse (renameEnv p e) = e :=
  funext fun i => renameVal_inverse p (e i)

theorem sitePred_rename (p : GroupPerm sizes) (s : m.RState) (env : Env sizes A)
    (site : KeyedChooseSite d FullVar MsgSetId) (msg : Val sizes A) :
    m.sitePred (m.renameFD p s) (renameEnv p env) site (renameVal p msg) ↔ m.sitePred s env site msg :=
  iff_of_rename_imp
    (fun q (x : m.RState × Env sizes A × Val sizes A) => (m.renameFD q x.1, renameEnv q x.2.1, renameVal q x.2.2))
    (fun q ⟨x, e, v⟩ => Prod.ext (m.renameFD_inverse q x) (Prod.ext (renameEnv_inverse q e) (renameVal_inverse q v)))
    (fun x => m.sitePred x.1 x.2.1 site x.2.2)
    (fun q ⟨x, e, v⟩ ⟨ht, hk, hact, hex⟩ => ⟨
      (getField_rename_atom_iff q m.sem.ops v _ _).mpr ht,
      by rw [getFields_rename, m.evalExpr_map_rename, hk],
      by cases hne : site.activeFieldNeq with
         | none => trivial
         | some paf =>
           rw [hne] at hact
           exact fun h => hact ((getField_rename_atom_iff q m.sem.ops v paf.1 paf.2).mp h),
      by rw [m.toEquivState_rename, ← renameEnv_push]
         exact (evalForm_equivariant q m.sem.ops _ _ (push e v) site.extraPred).mpr hex⟩)
    p (s, env, msg)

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

private theorem factsHold_msg_witness {s : m.RState} {env : Env sizes A}
    {facts : StepFacts d FullVar MapId MsgSetId} {bd : Nat} {src : SourceSpec MsgSetId}
    (hf : m.factsHold s env facts)
    (hml : facts.msgLocals.any (fun (b, mid) => b == bd && decide (mid = src.msid)) = true)
    (hmt : facts.msgTags.any (fun (b, tf, ta) => b == bd && tf == src.tagField && ta == src.tagAtom) = true) :
    Val.mem (env (facts.depth - 1 - bd)) (s.msgs src.msid) ∧
      getField m.sem.ops (env (facts.depth - 1 - bd)) src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom) := by
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hml hmt
  rcases hml with ⟨⟨_, _⟩, hm1, rfl, rfl⟩
  rcases hmt with ⟨⟨_, _, _⟩, hm2, ⟨rfl, rfl⟩, rfl⟩
  exact ⟨(hf.1 _ _ hm1).2, (hf.2.1 _ _ _ hm2).2⟩

private theorem shiftSimple_zero {d : Nat} {V : Type} :
    ∀ {e : Expr d V}, isSimple e = true → shiftSimple 0 e = e
  | .atom _, _ | .var _, _ | .localVar _, _ => rfl
  | .fnApp _ _, h => by
    simp only [isSimple, Bool.and_eq_true] at h
    simp only [shiftSimple, shiftSimple_zero h.1, shiftSimple_zero h.2]

private theorem shiftSimple_succ {d : Nat} {V : Type} (k : Nat) :
    ∀ {e : Expr d V}, isSimple e = true → shiftSimple (k + 1) e = shiftSimple 1 (shiftSimple k e)
  | .atom _, _ | .var _, _ => rfl
  | .localVar _, _ => by simp only [shiftSimple]; exact congrArg Expr.localVar (by omega)
  | .fnApp _ _, h => by
    simp only [isSimple, Bool.and_eq_true] at h
    simp only [shiftSimple, shiftSimple_succ k h.1, shiftSimple_succ k h.2]

private theorem isSimple_shiftSimple {d : Nat} {V : Type} (k : Nat) :
    ∀ {e : Expr d V}, isSimple e = true → isSimple (shiftSimple k e) = true
  | .atom _, _ | .var _, _ | .localVar _, _ => rfl
  | .fnApp _ _, h => by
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
    exact evalExpr_shiftSimple m.sem.ops _ _ env (push env w) 1 (fun _ => rfl) _ (isSimple_shiftSimple _ hs)
  have hshiftList : ∀ (atD : Nat) (kes : List (Expr d FullVar)), atD ≤ facts.depth → kes.all isSimple = true →
      (kes.map (shiftSimple (facts.depth + 1 - atD))).map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) (push env w)) =
      (kes.map (shiftSimple (facts.depth - atD))).map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) := by
    intro atD kes hle hall
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun e he => hshift atD e hle (List.all_eq_true.mp hall e he)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro bd msid hm; rcases hml bd msid hm with ⟨hlt, hmem⟩; dsimp only
    exact ⟨by omega, by have h : facts.depth + 1 - 1 - bd = (facts.depth - 1 - bd) + 1 := (by omega); rw [h]; exact hmem⟩
  · intro bd tf ta hm; rcases hmt bd tf ta hm with ⟨hlt, htag⟩; dsimp only
    exact ⟨by omega, by have h : facts.depth + 1 - 1 - bd = (facts.depth - 1 - bd) + 1 := (by omega); rw [h]; exact htag⟩
  · intro atD msid tf ta kfs kes hm; rcases hka atD msid tf ta kfs kes hm with ⟨hle, hbody⟩; dsimp only
    exact ⟨by omega, fun hall => by rw [hshiftList atD kes hle hall]; exact hbody hall⟩
  · intro atD osIdx kes hm; rcases hos atD osIdx kes hm with ⟨hle, hbody⟩; dsimp only
    exact ⟨by omega, fun hall => by rw [hshiftList atD kes hle hall]; exact hbody hall⟩
  · intro atD fe fa hm; rcases hna atD fe fa hm with ⟨hle, hbody⟩; dsimp only
    exact ⟨by omega, fun hs => by rw [hshift atD fe hle hs]; exact hbody hs⟩
  · intro atD mid kes hm; rcases hdom atD mid kes hm with ⟨hle, hbody⟩; dsimp only
    exact ⟨by omega, fun hall => by rw [hshiftList atD kes hle hall]; exact hbody hall⟩

private theorem zip_mem_eq_of_map_eq {α β : Type} :
    ∀ {xs : List α} {ys : List β} {f : α → Val sizes A} {g : β → Val sizes A},
      xs.map f = ys.map g → ∀ {x y}, (x, y) ∈ xs.zip ys → f x = g y
  | [], _, _, _, _, _, _, hm => by simp at hm
  | _, [], _, _, _, _, _, hm => by simp at hm
  | _ :: _, _ :: _, _, _, hmap, _, _, hm => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    simp only [List.zip_cons_cons, List.mem_cons] at hm
    rcases hm with heq | htail
    · injection heq with hx hy; subst hx; subst hy; exact hmap.1
    · exact zip_mem_eq_of_map_eq hmap.2 htail

private theorem checkChooseSiteValid_sound {s : m.RState} {env : Env sizes A}
    {facts : StepFacts d FullVar MapId MsgSetId} {site : KeyedChooseSite d FullVar MsgSetId}
    (hv : m.valid s) (hf : m.factsHold s env facts)
    (hvalid : checkChooseSiteValid m.ops.inv facts site = true)
    (hcond : ∀ ce sa, site.condExpr = some (ce, sa) →
      evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env ce ≠ Val.atom (m.sem.ops.atomVal sa)) :
    ∀ m1 m2, Val.mem m1 (s.msgs site.msid) → m.sitePred s env site m1 →
      Val.mem m2 (s.msgs site.msid) → m.sitePred s env site m2 →
      Val.apply m1 (Val.atom (m.sem.ops.atomVal site.projField)) =
        Val.apply m2 (Val.atom (m.sem.ops.atomVal site.projField)) := by
  have hwf := m.opsValid
  simp only [checkOpsValid, checkInvWellFormed, Bool.and_eq_true] at hwf
  intro m1 m2 hm1 hp1 hm2 hp2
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
      unfold sitePred at hp1 hp2
      rw [hmsid] at hm1 hm2; rw [htf, hta, hkfs] at hp1 hp2; rw [hpf]
      exact hv.2.1 src (List.mem_of_getElem? hsrc_at) m1 m2 hm1 hm2 hp1.1 hp2.1 (hp1.2.1.trans hp2.2.1.symm)
  | derived drIdx =>
    rw [hj] at hvalid; dsimp only at hvalid
    cases hdr_at : m.ops.inv.derived[drIdx]? with
    | none => rw [hdr_at] at hvalid; cases hvalid
    | some dr =>
      rw [hdr_at] at hvalid; dsimp only at hvalid
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
      rcases hvalid with ⟨⟨⟨⟨⟨⟨hmsid, htf⟩, hta⟩, hkfs⟩, hpf⟩, _⟩, hactOk⟩
      have hdr_mem := List.mem_of_getElem? hdr_at
      have hlt : dr.sourceIdx < m.ops.inv.sources.length :=
        of_decide_eq_true (List.all_eq_true.mp hwf.1.1.1.1.1.2.2 dr hdr_mem)
      have hsrc_at := List.getElem?_eq_getElem hlt
      have hact_of : ∀ msg, m.sitePred s env site msg → m.isActiveEntry msg dr.activeField dr.sentinelAtom := by
        intro msg hpm
        unfold isActiveEntry
        cases haf : dr.activeField with
        | none => trivial
        | some af =>
          cases hsa : dr.sentinelAtom with
          | none => trivial
          | some sa =>
            rw [haf, hsa] at hactOk; simp only [Bool.or_eq_true] at hactOk
            rcases hactOk with (hbyPred | hbyCond) | hbyFact
            · cases hafn : site.activeFieldNeq with
              | none => rw [hafn] at hbyPred; cases hbyPred
              | some paf =>
                rw [hafn] at hbyPred; simp only [Bool.and_eq_true, beq_iff_eq] at hbyPred
                rcases paf with ⟨_, _⟩; rcases hbyPred with ⟨rfl, rfl⟩
                have hne := hpm.2.2.1; rwa [hafn] at hne
            · cases hce : site.condExpr with
              | none => rw [hce] at hbyCond; cases hbyCond
              | some pce =>
                rcases pce with ⟨condE, condSa⟩
                rw [hce] at hbyCond; simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hbyCond
                rcases hbyCond with ⟨rfl, ⟨⟨_, ke⟩, hzip, rfl, heq⟩⟩
                have heq' := exprEqSimple_sound heq; subst heq'
                dsimp only
                rw [zip_mem_eq_of_map_eq (f := getField m.sem.ops msg) (g := evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) hpm.2.1 hzip]
                exact hcond condE condSa hce
            · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hbyFact
              rcases hbyFact with ⟨⟨atD, fe, fsa⟩, hmem_na, ⟨rfl, hsimp⟩, ⟨⟨_, ke⟩, hzip, rfl, heq⟩⟩
              have heq' := exprEqSimple_sound heq; subst heq'
              dsimp only
              rw [zip_mem_eq_of_map_eq (f := getField m.sem.ops msg) (g := evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) hpm.2.1 hzip]
              exact (hf.2.2.2.2.1 atD fe fsa hmem_na).2 hsimp
      have ha1 := hact_of m1 hp1; have ha2 := hact_of m2 hp2
      unfold sitePred at hp1 hp2
      rw [hmsid] at hm1 hm2; rw [htf, hta, hkfs] at hp1 hp2; rw [hpf]
      exact m.holdsDerived_uniformVal (hv.2.1 _ (List.getElem_mem hlt)) (hv.2.2.2.2 dr hdr_mem _ hsrc_at)
        hm1 hm2 hp1.1 hp2.1 ha1 ha2 (hp1.2.1.trans hp2.2.1.symm)

theorem evalChooseSite_equivariant (p : GroupPerm sizes) (s : m.RState) (env : Env sizes A)
    (facts : StepFacts d FullVar MapId MsgSetId) (site : KeyedChooseSite d FullVar MsgSetId)
    (hv : m.valid s) (hf : m.factsHold s env facts)
    (hvalid : checkChooseSiteValid m.ops.inv facts site = true) :
    m.evalChooseSite (m.renameFD p s) (renameEnv p env) site =
      (m.evalChooseSite s env site).map (renameVal p) := by
  unfold evalChooseSite
  cases hce : site.condExpr with
  | none =>
    exact chooseKeyedProj_equivariant p m.sem.valRank (s.msgs site.msid) _ _ _
      (m.sitePred_rename p s env site)
      (m.checkChooseSiteValid_sound hv hf hvalid (fun _ _ hc => by rw [hce] at hc; cases hc))
  | some pce =>
    rcases pce with ⟨ce, sa⟩
    dsimp only
    rw [m.toEquivState_rename, evalExpr_equivariant, evalExpr_equivariant]
    have hiff : renameVal p (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env ce) =
        Val.atom (m.sem.ops.atomVal sa) ↔
        evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env ce = Val.atom (m.sem.ops.atomVal sa) :=
      ⟨fun h => (renameVal_injective p).mp h, fun h => by rw [h]; rfl⟩
    by_cases hc : evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env ce = Val.atom (m.sem.ops.atomVal sa)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hc)), ite_eq_left_of_eq_true _ _ (eq_true hc)]; rfl
    · have hc' : ¬ (renameVal p (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env ce) =
          Val.atom (m.sem.ops.atomVal sa)) := fun h => hc (hiff.mp h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc'), ite_eq_right_of_eq_false _ _ (eq_false hc)]
      exact chooseKeyedProj_equivariant p m.sem.valRank (s.msgs site.msid) _ _ _
        (m.sitePred_rename p s env site)
        (m.checkChooseSiteValid_sound hv hf hvalid
          (fun _ _ h => by rw [hce] at h; injection h with heq; injection heq with h1 h2; subst h1; subst h2; exact hc))

-- Evaluate a list of StepItems parameterized by completion (`onNil`) and empty-witness (`onChooseNone`).
private def runStepItems (onNil : Env sizes A → Prop) (onChooseNone : Prop) (s : m.RState) :
    Env sizes A → List (StepItem d FullVar MapId MsgSetId) → Prop
  | env, [] => onNil env
  | env, item :: rest =>
    let sE := m.toEquivState s
    match item with
    | .bindSet sp => ∃ w, evalSetPred m.sem.ops sE sE env sp w ∧ runStepItems onNil onChooseNone s (push env w) rest
    | .bindMsg msid => ∃ w, Val.mem w (s.msgs msid) ∧ runStepItems onNil onChooseNone s (push env w) rest
    | .letExpr e => runStepItems onNil onChooseNone s (push env (evalExpr m.sem.ops sE sE env e)) rest
    | .guard f => evalForm m.sem.ops sE sE env f ∧ runStepItems onNil onChooseNone s env rest
    | .guardKeyAbsent msid tf ta kfs kes =>
      (∀ msg, Val.mem msg (s.msgs msid) →
        getField m.sem.ops msg tf = Val.atom (m.sem.ops.atomVal ta) →
        getFields m.sem.ops msg kfs ≠ kes.map (evalExpr m.sem.ops sE sE env)) ∧
      runStepItems onNil onChooseNone s env rest
    | .guardMsgTag lidx tf ta =>
      getField m.sem.ops (env lidx) tf = Val.atom (m.sem.ops.atomVal ta) ∧
      runStepItems onNil onChooseNone s env rest
    | .guardOneShot osIdx kes =>
      (∀ os, m.ops.inv.oneShots[osIdx]? = some os →
        ∃ k : MapKey sizes (m.ops.mapSchema os.mapId).keyGroups,
          mapKeyToVals k = kes.map (evalExpr m.sem.ops sE sE env) ∧
          m.entryVal (s.maps os.mapId k) os.guardField = Val.atom (m.sem.ops.atomVal os.freshAtom)) ∧
      runStepItems onNil onChooseNone s env rest
    | .guardNeqAtom e a =>
      evalExpr m.sem.ops sE sE env e ≠ Val.atom (m.sem.ops.atomVal a) ∧
      runStepItems onNil onChooseNone s env rest
    | .guardInMapDom mid kes =>
      (∃ k : MapKey sizes (m.ops.mapSchema mid).keyGroups,
        mapKeyToVals k = kes.map (evalExpr m.sem.ops sE sE env)) ∧
      runStepItems onNil onChooseNone s env rest
    | .choose site =>
      match m.evalChooseSite s env site with
      | none => onChooseNone
      | some v => runStepItems onNil onChooseNone s (push env v) rest

def evalStepItems (s : m.RState) (env : Env sizes A) (items : List (StepItem d FullVar MapId MsgSetId))
    (envOut : Env sizes A) : Prop :=
  m.runStepItems (fun e => envOut = e) False s env items

def stepItemsError (s : m.RState) (env : Env sizes A) (items : List (StepItem d FullVar MapId MsgSetId)) : Prop :=
  m.runStepItems (fun _ => False) True s env items

private theorem map_shiftSimple_zero {d : Nat} {V : Type} :
    ∀ {kes : List (Expr d V)}, kes.all isSimple = true → kes.map (shiftSimple 0) = kes
  | [], _ => rfl
  | _ :: _, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [List.map_cons, shiftSimple_zero hall.1, map_shiftSimple_zero hall.2]

private theorem mem_cons_intro {α : Type} {x : α} {xs : List α} {P : α → Prop}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y :=
  fun _ h => (List.mem_cons.mp h).elim (fun he => he ▸ hx) (hxs _)

private theorem evalStepItems_factsHold_step {s : m.RState} {env : Env sizes A}
    {fIn : StepFacts d FullVar MapId MsgSetId}
    (hf : m.factsHold s env fIn) :
    (∀ msid w, Val.mem w (s.msgs msid) →
      m.factsHold s (push env w) { fIn with depth := fIn.depth + 1, msgLocals := (fIn.depth, msid) :: fIn.msgLocals }) ∧
    (∀ msid tf ta kfs kes,
      (∀ msg, Val.mem msg (s.msgs msid) → getField m.sem.ops msg tf = Val.atom (m.sem.ops.atomVal ta) →
        getFields m.sem.ops msg kfs ≠ kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)) →
      m.factsHold s env { fIn with keyAbsents := (fIn.depth, msid, tf, ta, kfs, kes) :: fIn.keyAbsents }) ∧
    (∀ lidx tf ta, lidx < fIn.depth →
      getField m.sem.ops (env lidx) tf = Val.atom (m.sem.ops.atomVal ta) →
      m.factsHold s env { fIn with msgTags := (fIn.depth - 1 - lidx, tf, ta) :: fIn.msgTags }) ∧
    (∀ osIdx kes,
      (∀ os, m.ops.inv.oneShots[osIdx]? = some os →
        ∃ k : MapKey sizes (m.ops.mapSchema os.mapId).keyGroups,
          mapKeyToVals k = kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) ∧
          m.entryVal (s.maps os.mapId k) os.guardField = Val.atom (m.sem.ops.atomVal os.freshAtom)) →
      m.factsHold s env { fIn with oneShots := (fIn.depth, osIdx, kes) :: fIn.oneShots }) ∧
    (∀ e a, evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env e ≠ Val.atom (m.sem.ops.atomVal a) →
      m.factsHold s env { fIn with neqAtoms := (fIn.depth, e, a) :: fIn.neqAtoms }) ∧
    (∀ mid kes,
      (∃ k : MapKey sizes (m.ops.mapSchema mid).keyGroups,
        mapKeyToVals k = kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)) →
      m.factsHold s env { fIn with inMapDoms := (fIn.depth, mid, kes) :: fIn.inMapDoms }) := by
  refine ⟨fun msid w hw => ?_, fun _ _ _ _ _ h => ?_, fun lidx _ _ hlt h => ?_, fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_⟩
  · have hf' := m.factsHold_push hf w
    exact ⟨fun bd mid hm => mem_cons_intro (P := fun p => p.1 < fIn.depth + 1 ∧ Val.mem (push env w (fIn.depth + 1 - 1 - p.1)) (s.msgs p.2))
        ⟨by omega, by have h0 : fIn.depth + 1 - 1 - fIn.depth = 0 := (by omega); rw [h0]; exact hw⟩ (fun ⟨b, id⟩ => hf'.1 b id) (bd, mid) hm,
      hf'.2.1, hf'.2.2.1, hf'.2.2.2.1, hf'.2.2.2.2.1, hf'.2.2.2.2.2⟩
  · exact ⟨hf.1, hf.2.1, fun atD mid tf' ta' kfs' kes' hm => by
        rcases List.mem_cons.mp hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ht
        · exact ⟨Nat.le_refl _, fun hall => by rw [Nat.sub_self, map_shiftSimple_zero hall]; exact h⟩
        · exact hf.2.2.1 atD mid tf' ta' kfs' kes' ht,
      hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  · exact ⟨hf.1, fun bd tf' ta' hm => by
        dsimp only at hm ⊢
        rcases List.mem_cons.mp hm with ⟨rfl, rfl, rfl⟩ | ht
        · exact ⟨by omega, by have hi : fIn.depth - 1 - (fIn.depth - 1 - lidx) = lidx := (by omega); rw [hi]; exact h⟩
        · exact hf.2.1 bd tf' ta' ht,
      hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  · exact ⟨hf.1, hf.2.1, hf.2.2.1, fun atD oi kes' hm => by
        rcases List.mem_cons.mp hm with ⟨rfl, rfl, rfl⟩ | ht
        · exact ⟨Nat.le_refl _, fun hall => by rw [Nat.sub_self, map_shiftSimple_zero hall]; exact h⟩
        · exact hf.2.2.2.1 atD oi kes' ht,
      hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  · exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun atD fe fa hm => by
        rcases List.mem_cons.mp hm with ⟨rfl, rfl, rfl⟩ | ht
        · exact ⟨Nat.le_refl _, fun hs => by rw [Nat.sub_self, shiftSimple_zero hs]; exact h⟩
        · exact hf.2.2.2.2.1 atD fe fa ht,
      hf.2.2.2.2.2⟩
  · exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, fun atD mid' kes' hm => by
        rcases List.mem_cons.mp hm with ⟨rfl, rfl, rfl⟩ | ht
        · exact ⟨Nat.le_refl _, fun hall => by rw [Nat.sub_self, map_shiftSimple_zero hall]; exact h⟩
        · exact hf.2.2.2.2.2 atD mid' kes' ht⟩

theorem evalStepItems_factsHold {s : m.RState} :
    ∀ {items : List (StepItem d FullVar MapId MsgSetId)} {env envOut : Env sizes A}
      {fIn fOut : StepFacts d FullVar MapId MsgSetId},
      m.factsHold s env fIn →
      checkStepItems m.ops.inv fIn items = some fOut →
      m.evalStepItems s env items envOut →
      m.factsHold s envOut fOut
  | [], _, _, _, _, hf, hc, hev => by
    simp only [checkStepItems, Option.some.injEq] at hc; subst hc
    simp only [evalStepItems, runStepItems] at hev; subst hev; exact hf
  | item :: _, env, _, _, _, hf, hc, hev => by
    have hstep := m.evalStepItems_factsHold_step hf
    cases item with
    | bindSet _ => rcases hev with ⟨w, _, hrest⟩; exact evalStepItems_factsHold (m.factsHold_push hf w) hc hrest
    | bindMsg msid => rcases hev with ⟨w, hw, hrest⟩; exact evalStepItems_factsHold (hstep.1 msid w hw) hc hrest
    | letExpr _ => exact evalStepItems_factsHold (m.factsHold_push hf _) hc hev
    | guard _ => unfold checkStepItems at hc; dsimp only at hc; exact evalStepItems_factsHold hf hc hev.2
    | guardKeyAbsent msid tf ta kfs kes => exact evalStepItems_factsHold (hstep.2.1 msid tf ta kfs kes hev.1) hc hev.2
    | guardMsgTag lidx tf ta =>
      unfold checkStepItems at hc; dsimp only at hc
      split at hc
      · rename_i hlt; exact evalStepItems_factsHold (hstep.2.2.1 lidx tf ta hlt hev.1) hc hev.2
      · cases hc
    | guardOneShot osIdx kes => exact evalStepItems_factsHold (hstep.2.2.2.1 osIdx kes hev.1) hc hev.2
    | guardNeqAtom e a => exact evalStepItems_factsHold (hstep.2.2.2.2.1 e a hev.1) hc hev.2
    | guardInMapDom mid kes => exact evalStepItems_factsHold (hstep.2.2.2.2.2 mid kes hev.1) hc hev.2
    | choose site =>
      unfold checkStepItems at hc; dsimp only at hc
      split at hc
      · simp only [evalStepItems, runStepItems] at hev
        cases hcs : m.evalChooseSite s env site with
        | none => rw [hcs] at hev; exact False.elim hev
        | some v => rw [hcs] at hev; exact evalStepItems_factsHold (m.factsHold_push hf v) hc hev
      · cases hc

private theorem runStepItems_rename_imp (p : GroupPerm sizes) (s : m.RState) (hv : m.valid s)
    {onNil onNil' : Env sizes A → Prop} {onChooseNone : Prop}
    (hNil : ∀ e, onNil e → onNil' (renameEnv p e)) :
    ∀ {items : List (StepItem d FullVar MapId MsgSetId)} {env : Env sizes A}
      {fIn fOut : StepFacts d FullVar MapId MsgSetId},
      m.factsHold s env fIn →
      checkStepItems m.ops.inv fIn items = some fOut →
      m.runStepItems onNil onChooseNone s env items →
      m.runStepItems onNil' onChooseNone (m.renameFD p s) (renameEnv p env) items
  | [], env, _, _, _, _, hev => hNil env hev
  | item :: _, env, fIn, _, hf, hc, hev => by
    have hstep := m.evalStepItems_factsHold_step hf
    cases item with
    | bindSet sp =>
      rcases hev with ⟨w, hw, hrest⟩
      refine ⟨renameVal p w, ?_, by rw [← renameEnv_push]; exact runStepItems_rename_imp p s hv hNil (m.factsHold_push hf w) hc hrest⟩
      rw [m.toEquivState_rename]; exact (evalSetPred_equivariant p m.sem.ops _ _ env sp w).mpr hw
    | bindMsg msid =>
      rcases hev with ⟨w, hw, hrest⟩
      exact ⟨renameVal p w, (Val.mem_rename p w _).mpr hw,
        by rw [← renameEnv_push]; exact runStepItems_rename_imp p s hv hNil (hstep.1 msid w hw) hc hrest⟩
    | letExpr e =>
      change m.runStepItems onNil' onChooseNone (m.renameFD p s) (push (renameEnv p env)
        (evalExpr m.sem.ops (m.toEquivState (m.renameFD p s)) (m.toEquivState (m.renameFD p s)) (renameEnv p env) e)) _
      rw [m.toEquivState_rename, evalExpr_equivariant, ← renameEnv_push]
      exact runStepItems_rename_imp p s hv hNil (m.factsHold_push hf _) hc hev
    | guard f =>
      exact ⟨by rw [m.toEquivState_rename]; exact (evalForm_equivariant p m.sem.ops _ _ env f).mpr hev.1,
             runStepItems_rename_imp p s hv hNil hf hc hev.2⟩
    | guardKeyAbsent msid tf ta kfs kes =>
      refine ⟨fun msg hm ht hke => ?_, runStepItems_rename_imp p s hv hNil (hstep.2.1 msid tf ta kfs kes hev.1) hc hev.2⟩
      rw [m.evalExpr_map_rename] at hke
      exact hev.1 _ ((Val.mem_rename_inv p _ _).mpr hm) (getField_rename_inv_atom p m.sem.ops msg _ _ ht)
        (list_map_renameVal_inj p (by rw [← getFields_rename, renameVal_right]; exact hke))
    | guardMsgTag lidx tf ta =>
      unfold checkStepItems at hc; dsimp only at hc
      split at hc
      · rename_i hlt
        exact ⟨(getField_rename_atom_iff p m.sem.ops (env lidx) tf ta).mpr hev.1,
               runStepItems_rename_imp p s hv hNil (hstep.2.2.1 lidx tf ta hlt hev.1) hc hev.2⟩
      · cases hc
    | guardOneShot osIdx kes =>
      refine ⟨fun os hos => ?_, runStepItems_rename_imp p s hv hNil (hstep.2.2.2.1 osIdx kes hev.1) hc hev.2⟩
      rcases hev.1 os hos with ⟨k, hk, hfr⟩
      refine ⟨renameMapKey p k, by rw [m.evalExpr_map_rename, mapKeyToVals_rename, hk], ?_⟩
      change m.entryVal (renameVal p (s.maps os.mapId (renameMapKey p.inverse (renameMapKey p k)))) os.guardField = _
      rw [renameMapKey_left, m.entryVal_rename, hfr]; rfl
    | guardNeqAtom e a =>
      refine ⟨?_, runStepItems_rename_imp p s hv hNil (hstep.2.2.2.2.1 e a hev.1) hc hev.2⟩
      rw [m.toEquivState_rename, evalExpr_equivariant]
      exact fun h => hev.1 ((renameVal_injective p).mp h)
    | guardInMapDom mid kes =>
      refine ⟨?_, runStepItems_rename_imp p s hv hNil (hstep.2.2.2.2.2 mid kes hev.1) hc hev.2⟩
      rcases hev.1 with ⟨k, hk⟩
      exact ⟨renameMapKey p k, by rw [m.evalExpr_map_rename, mapKeyToVals_rename, hk]⟩
    | choose site =>
      unfold checkStepItems at hc; dsimp only at hc
      split at hc
      · rename_i hsiteOk
        simp only [runStepItems] at hev ⊢
        rw [m.evalChooseSite_equivariant p s env fIn site hv hf hsiteOk]
        cases hcs : m.evalChooseSite s env site with
        | none => rw [hcs] at hev; exact hev
        | some v =>
          rw [hcs] at hev; simp only [Option.map_some]; rw [← renameEnv_push]
          exact runStepItems_rename_imp p s hv hNil (m.factsHold_push hf v) hc hev
      · cases hc

theorem evalStepItems_rename_imp (p : GroupPerm sizes) (s : m.RState) (hv : m.valid s)
    {items : List (StepItem d FullVar MapId MsgSetId)} {env envOut : Env sizes A}
    {fIn fOut : StepFacts d FullVar MapId MsgSetId}
    (hf : m.factsHold s env fIn) (hc : checkStepItems m.ops.inv fIn items = some fOut)
    (hev : m.evalStepItems s env items envOut) :
    m.evalStepItems (m.renameFD p s) (renameEnv p env) items (renameEnv p envOut) :=
  m.runStepItems_rename_imp p s hv (fun _ h => h ▸ rfl) hf hc hev

theorem stepItemsError_rename_imp (p : GroupPerm sizes) (s : m.RState) (hv : m.valid s)
    {items : List (StepItem d FullVar MapId MsgSetId)} {env : Env sizes A}
    {fIn fOut : StepFacts d FullVar MapId MsgSetId}
    (hf : m.factsHold s env fIn) (hc : checkStepItems m.ops.inv fIn items = some fOut)
    (herr : m.stepItemsError s env items) :
    m.stepItemsError (m.renameFD p s) (renameEnv p env) items :=
  m.runStepItems_rename_imp p s hv (fun _ h => h) hf hc herr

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

private abbrev evalFieldPairs (s : m.RState) (env : Env sizes A) (fs : List (Nat × Expr d FullVar)) :
    List (Nat × Val sizes A) :=
  fs.map (fun (f, e) => (f, evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env e))

private theorem evalFieldPairs_fst (s : m.RState) (env : Env sizes A) (fs : List (Nat × Expr d FullVar)) :
    (m.evalFieldPairs s env fs).map Prod.fst = fs.map Prod.fst := by
  rw [List.map_map]; rfl

theorem initial_valid (s : m.RState) (hi : m.rawConcrete.initial s) : m.valid s := by
  rcases hi with ⟨ib, ws, _, _, hmi, hmsgs⟩
  have hv := m.opsValid
  simp only [checkOpsValid, Bool.and_eq_true] at hv
  have hib := List.all_eq_true.mp hv.1.1.1.1.2 ib (m.completeIB ib)
  refine ⟨fun msid => (by rw [hmsgs msid]; exact Val.isSet_set []),
    fun src _ _ _ hm => (by rw [hmsgs src.msid, Val.mem_set_iff] at hm; cases hm),
    fun _ _ src _ _ _ _ hm => (by rw [hmsgs src.msid, Val.mem_set_iff] at hm; cases hm),
    ?_,
    fun dr _ _ _ _ hm => (by rw [hmsgs dr.msid, Val.mem_set_iff] at hm; cases hm)⟩
  intro pm hpm src _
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
    have hmem_af : (pm.activeField, Expr.atom pm.sentinelAtom) ∈ fields :=
      lookupFieldExpr_mem (lookupFieldExpr_atom_eq_true hlu)
    refine ⟨fun k => ?_, fun k hne => ?_⟩
    · rw [hinit k]
      have hhr := hasRecordFields_recLit m.sem.ops m.sem.atomVal_inj
        (m.evalFieldPairs s (pushList (pushList emptyEnv ws) (mapKeyToVals k)) fields)
        (m.evalFieldPairs_fst .. ▸ hnd')
      rw [m.evalFieldPairs_fst, hfids] at hhr
      simpa only [evalFieldPairs, List.map_map, Function.comp_def] using hhr
    · exfalso; apply hne; rw [hinit k]
      have hmem_ps : (pm.activeField, Val.atom (m.sem.ops.atomVal pm.sentinelAtom)) ∈
          m.evalFieldPairs s (pushList (pushList emptyEnv ws) (mapKeyToVals k)) fields :=
        List.mem_map.mpr ⟨(pm.activeField, Expr.atom pm.sentinelAtom), hmem_af, rfl⟩
      simpa only [evalFieldPairs, List.map_map, Function.comp_def] using
        getField_recLit m.sem.ops m.sem.atomVal_inj _ (m.evalFieldPairs_fst .. ▸ hnd') hmem_ps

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
    exact ⟨fun | Or.inl h => Or.inl h | Or.inr h => Or.inr ⟨r, rfl, h⟩,
           fun | Or.inl h => Or.inl h | Or.inr ⟨_, hr', h⟩ => Or.inr (Option.some.inj hr' ▸ h)⟩

private theorem recAdd_getField {s : m.RState} {env : Env sizes A} {rec : RecAdd d FullVar}
    (hnd : listNodupNat (rec.fields.map Prod.fst) = true) {fid : Nat} {e : Expr d FullVar}
    (hlu : lookupFieldExpr rec.fields fid = some e) :
    getField m.sem.ops (m.evalRecAddVal s env rec) fid =
      evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env e := by
  unfold evalRecAddVal
  have hmem : (fid, evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env e) ∈ m.evalFieldPairs s env rec.fields :=
    List.mem_map.mpr ⟨(fid, e), lookupFieldExpr_mem hlu, rfl⟩
  simpa only [evalFieldPairs, List.map_map, Function.comp_def] using
    getField_recLit m.sem.ops m.sem.atomVal_inj _ (m.evalFieldPairs_fst .. ▸ listNodupNat_sound hnd) hmem

private theorem recAdd_tag_ne_false {s : m.RState} {env : Env sizes A} {rec : RecAdd d FullVar}
    (hnd : listNodupNat (rec.fields.map Prod.fst) = true) {fid a b : Nat}
    (hlu : lookupFieldExpr rec.fields fid = some (.atom a)) (hne : a ≠ b)
    (htag : getField m.sem.ops (m.evalRecAddVal s env rec) fid = Val.atom (m.sem.ops.atomVal b)) : False := by
  rw [m.recAdd_getField hnd hlu] at htag
  exact hne (m.sem.atomVal_inj a b (Val.atom_inj htag))

private theorem recAdd_getFields {s : m.RState} {env : Env sizes A} {rec : RecAdd d FullVar}
    (hnd : listNodupNat (rec.fields.map Prod.fst) = true) {fids : List Nat} {es : List (Expr d FullVar)}
    (h : collectFieldExprs rec.fields fids = some es) :
    getFields m.sem.ops (m.evalRecAddVal s env rec) fids =
      es.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) :=
  (list_mapM_option_map (lookupFieldExpr rec.fields)
    (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)
    (getField m.sem.ops (m.evalRecAddVal s env rec))
    (fun _ _ hl => (m.recAdd_getField hnd hl).symm) h).symm

private theorem evalKeySlotExpr_eval {s : m.RState} {env : Env sizes A}
    {wkes : List (Expr d FullVar)} {ks : List KeySlotSpec} {out : List (Expr d FullVar)}
    (h : ks.mapM (evalKeySlotExpr wkes) = some out) :
    out.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) =
      ks.map (m.evalKeySlot (wkes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env))) :=
  list_mapM_option_map (evalKeySlotExpr wkes)
    (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)
    (m.evalKeySlot (wkes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)))
    (fun k e hk => by
      cases k with
      | constAtom _ => simp only [evalKeySlotExpr, Option.some.injEq] at hk; subst hk; rfl
      | mapKey _ =>
        simp only [evalKeySlotExpr] at hk
        simp only [evalKeySlot, List.getD_eq_getElem?_getD, List.getElem?_map, hk, Option.map_some, Option.getD_some])
    h

private theorem eval_mapVar_field {s : m.RState} {env : Env sizes A} {mid : MapId}
    {kes : List (Expr d FullVar)} {k : MapKey sizes (m.ops.mapSchema mid).keyGroups}
    (hk : mapKeyToVals k = kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)) (fid : Nat) :
    evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env
      (.fnApp (applyChainExpr (.var (m.ops.mapVar mid)) kes) (.atom fid)) =
      getField m.sem.ops (s.maps mid k) fid := by
  change Val.apply (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env
    (applyChainExpr (.var (m.ops.mapVar mid)) kes)) (Val.atom (m.sem.ops.atomVal fid)) = _
  rw [evalExpr_applyChainExpr]
  simp only [evalExpr, evalExprRec, m.toEquivState_mapVar, ← hk, buildNestedMap_apply]; rfl

private theorem evalMapKeyBindingExpr_eval {s : m.RState} {env : Env sizes A}
    {mid : MapId} {kes : List (Expr d FullVar)} {k : MapKey sizes (m.ops.mapSchema mid).keyGroups}
    (hk : mapKeyToVals k = kes.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env))
    {bs : List MapKeyBinding} {out : List (Expr d FullVar)}
    (h : bs.mapM (evalMapKeyBindingExpr (m.ops.mapVar mid) kes) = some out) :
    out.map (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env) =
      bs.map (m.evalMapKeyBinding (mapKeyToVals k) (s.maps mid k)) :=
  list_mapM_option_map (evalMapKeyBindingExpr (m.ops.mapVar mid) kes)
    (evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) env)
    (m.evalMapKeyBinding (mapKeyToVals k) (s.maps mid k))
    (fun b e hb => by
      cases b with
      | mapKey _ =>
        simp only [evalMapKeyBindingExpr] at hb
        simp only [evalMapKeyBinding, hk, List.getD_eq_getElem?_getD, List.getElem?_map, hb, Option.map_some, Option.getD_some]
      | entryField fid =>
        simp only [evalMapKeyBindingExpr, Option.some.injEq] at hb; subst hb
        exact m.eval_mapVar_field hk fid)
    h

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
    | setEntry kes valE =>
      cases valE with
      | atom a =>
        rw [hgf] at hcheck; dsimp only at hcheck
        split at hcheck
        · rename_i hne; injection hcheck with hw; subst hw; rcases hstep with ⟨k, hk, hup⟩
          refine ⟨k, hk, ?_, fun k' hne' => by simp only [hup k', hne', ↓reduceIte]⟩
          simp only [entryVal, hgf, hup k, ↓reduceIte, evalExpr]
          exact fun he => by simp only [bne_iff_ne] at hne; exact hne (m.sem.atomVal_inj a os.freshAtom (Val.atom_inj he))
        · cases hcheck
      | _ => rw [hgf] at hcheck; dsimp only at hcheck; cases hcheck
    | _ => rw [hgf] at hcheck; cases hcheck
  | some gf =>
    cases ms with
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
            · rename_i hne; injection hcheck with hw; subst hw; rcases hstep with ⟨k, hk, hup⟩
              refine ⟨k, hk, ?_, fun k' hne' => by simp only [hup k', hne', ↓reduceIte]⟩
              simp only [entryVal, hgf, hup k, ↓reduceIte]
              exact applyFieldUpdates_getField_mem_ne_atom m.sem.ops m.sem.atomVal_inj
                (by simp only [bne_iff_ne] at hne; exact hne) (s.maps os.mapId k) (m.evalFieldPairs s env us)
                (m.evalFieldPairs_fst .. ▸ listNodupNat_sound hnd)
                (List.mem_map.mpr ⟨(gf, Expr.atom a), lookupFieldExpr_mem hlu, rfl⟩)
            · cases hcheck
          | _ => rw [hlu] at hcheck; dsimp only at hcheck; cases hcheck
      · cases hcheck
    | _ => rw [hgf] at hcheck; simp only at hcheck; cases hcheck

private theorem entryVal_fresh_of_nonFreshWrite {s t : m.RState} {env : Env sizes A}
    {os : OneShotSpec MapId} {ms : MapStep d FullVar} {wkes : List (Expr d FullVar)}
    (hnf : checkNonFreshWrite os ms = some wkes) (hstep : m.evalMapStep s t env os.mapId ms)
    (k : MapKey sizes (m.ops.mapSchema os.mapId).keyGroups)
    (hfresh : m.entryVal (t.maps os.mapId k) os.guardField = Val.atom (m.sem.ops.atomVal os.freshAtom)) :
    m.entryVal (s.maps os.mapId k) os.guardField = Val.atom (m.sem.ops.atomVal os.freshAtom) := by
  rcases m.checkNonFreshWrite_sound hnf hstep with ⟨k0, _, hne0, hoth⟩
  by_cases heqk : k = k0
  · subst heqk; exact absurd hfresh hne0
  · rwa [hoth k heqk] at hfresh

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
    cases ms with
    | keep => rw [hgf] at hfresh; rw [hstep] at hfresh; exact hfresh
    | setEntry kes valE =>
      cases valE with
      | atom a =>
        rw [hgf] at hcheck; dsimp only at hcheck
        rw [← hgf]
        exact m.entryVal_fresh_of_nonFreshWrite (wkes := kes)
          (by unfold checkNonFreshWrite; simp only [hgf, hcheck, ↓reduceIte]) hstep k hfresh
      | _ => rw [hgf] at hcheck; try dsimp only at hcheck; cases hcheck
    | updateFields _ _ _ => rw [hgf] at hcheck; try dsimp only at hcheck; cases hcheck
  | some gf =>
    cases ms with
    | keep => rw [hgf] at hfresh; rw [hstep] at hfresh; exact hfresh
    | setEntry _ _ => rw [hgf] at hcheck; simp only at hcheck; cases hcheck
    | updateFields kes us pj =>
      rw [hgf] at hcheck; dsimp only at hcheck; simp only [Bool.and_eq_true] at hcheck
      rcases hcheck with ⟨hnd, hluOk⟩
      cases hlu : lookupFieldExpr us gf with
      | none =>
        rw [hgf] at hfresh
        rcases hstep with ⟨k0, _, hup⟩
        by_cases heqk : k = k0
        · subst heqk; simp only [entryVal, hup k, ↓reduceIte] at hfresh ⊢
          exact applyFieldUpdates_getField_not_mem_eq_atom m.sem.ops m.sem.atomVal_inj (s.maps os.mapId k)
            (m.evalFieldPairs s env us) (m.evalFieldPairs_fst .. ▸ not_mem_of_lookupFieldExpr_none hlu) hfresh
        · simp only [hup k, heqk, ↓reduceIte] at hfresh; exact hfresh
      | some e =>
        cases e with
        | atom a =>
          rw [hlu] at hluOk; dsimp only at hluOk
          rw [← hgf]
          exact m.entryVal_fresh_of_nonFreshWrite (wkes := kes)
            (by unfold checkNonFreshWrite; simp only [hgf, hnd, ↓reduceIte, hlu, hluOk]) hstep k hfresh
        | _ => rw [hlu] at hluOk; dsimp only at hluOk; cases hluOk

private theorem checkSourceRecAdd_sound {s : m.RState} {envOut : Env sizes A}
    {facts : StepFacts d FullVar MapId MsgSetId} {srcIdx : Nat} {src : SourceSpec MsgSetId}
    {r : RecAdd d FullVar} {j : SourceAddJust}
    (hv : m.valid s) (hfacts : m.factsHold s envOut facts)
    (hsrcAt : m.ops.inv.sources[srcIdx]? = some src)
    (hnd : listNodupNat (r.fields.map Prod.fst) = true)
    (hjOk : checkSourceRecAdd m.ops.inv facts src.msid srcIdx src r j = true)
    (hrtag : getField m.sem.ops (m.evalRecAddVal s envOut r) src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom)) :
    ∀ old, Val.mem old (s.msgs src.msid) →
      getField m.sem.ops old src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom) →
      getFields m.sem.ops old src.keyFields ≠ getFields m.sem.ops (m.evalRecAddVal s envOut r) src.keyFields := by
  intro old hold hotag
  unfold checkSourceRecAdd at hjOk
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hjOk
  cases j with
  | diffTag =>
    rcases lookupFieldExpr_atom_bne_true hjOk with ⟨_, hlu, hne⟩
    exact False.elim (m.recAdd_tag_ne_false hnd hlu hne hrtag)
  | byKeyAbsent =>
    cases hlu : lookupFieldExpr r.fields src.tagField <;> rw [hlu] at hjOk
    · cases hjOk
    · rename_i te; cases te <;> try cases hjOk
      cases hck : collectFieldExprs r.fields src.keyFields <;> rw [hck] at hjOk
      · cases hjOk
      · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at hjOk
        rcases hjOk with ⟨_, ⟨⟨atD, _, _, _, _, kes'⟩, hkaMem, ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hsimp⟩, heq⟩⟩⟩
        rw [m.recAdd_getFields hnd hck, ← listExprEqSimple_sound heq]
        exact (hfacts.2.2.1 atD src.msid src.tagField src.tagAtom src.keyFields kes' hkaMem).2 hsimp old hold hotag
  | byOneShot osIdx =>
    dsimp only at hjOk
    cases hosAt : m.ops.inv.oneShots[osIdx]? <;> rw [hosAt] at hjOk
    · cases hjOk
    · rename_i os
      cases hlu : lookupFieldExpr r.fields src.tagField <;> rw [hlu] at hjOk
      · cases hjOk
      · rename_i te; cases te <;> try cases hjOk
        cases hck : collectFieldExprs r.fields src.keyFields <;> rw [hck] at hjOk
        · cases hjOk
        · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hjOk
          rcases hjOk with ⟨⟨hsi, _⟩, ⟨⟨atD, oi, kes'⟩, hosMem, ⟨rfl, hsimp⟩, hmatch⟩⟩
          cases hkm : os.keyMatch.mapM (evalKeySlotExpr (kes'.map (shiftSimple (facts.depth - atD)))) <;> rw [hkm] at hmatch
          · cases hmatch
          · rcases (hfacts.2.2.2.1 atD oi kes' hosMem).2 hsimp os hosAt with ⟨k, hk, hfresh⟩
            rw [m.recAdd_getFields hnd hck, ← listExprEqSimple_sound hmatch, m.evalKeySlotExpr_eval hkm, ← hk]
            exact hv.2.2.1 os (List.mem_of_getElem? hosAt) src (hsi ▸ hsrcAt) k hfresh old hold hotag

private theorem checkOneShotRecAdd_sound {s t : m.RState} {envOut : Env sizes A}
    {facts : StepFacts d FullVar MapId MsgSetId} {os : OneShotSpec MapId} {src : SourceSpec MsgSetId}
    {mapSteps : MapId → MapStep d FullVar} {r : RecAdd d FullVar}
    (hosWf : (List.range (m.ops.mapSchema os.mapId).keyGroups.length).all (fun i =>
      os.keyMatch.any (fun ks => match ks with | .mapKey j => j == i | .constAtom _ => false)) = true)
    (hfacts : m.factsHold s envOut facts)
    (hmapStep : m.evalMapStep s t envOut os.mapId (mapSteps os.mapId))
    (hnd : listNodupNat (r.fields.map Prod.fst) = true)
    (hosRec : checkOneShotRecAdd os src facts mapSteps r = true)
    {k : MapKey sizes (m.ops.mapSchema os.mapId).keyGroups}
    (hfresh : m.entryVal (t.maps os.mapId k) os.guardField = Val.atom (m.sem.ops.atomVal os.freshAtom))
    (htag : getField m.sem.ops (m.evalRecAddVal s envOut r) src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom)) :
    getFields m.sem.ops (m.evalRecAddVal s envOut r) src.keyFields ≠ os.keyMatch.map (m.evalKeySlot (mapKeyToVals k)) := by
  unfold checkOneShotRecAdd at hosRec
  cases hlu : lookupFieldExpr r.fields src.tagField <;> rw [hlu] at hosRec
  · cases hosRec
  · rename_i te; cases te <;> try cases hosRec
    rename_i tv; dsimp only at hosRec
    by_cases hne_t : (tv != src.tagAtom) = true
    · exact False.elim (m.recAdd_tag_ne_false hnd hlu (bne_iff_ne.mp hne_t) htag)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hne_t)] at hosRec
      cases hck : collectFieldExprs r.fields src.keyFields <;> rw [hck] at hosRec
      · cases hosRec
      · simp only [Bool.or_eq_true] at hosRec
        intro hkeq; rw [m.recAdd_getFields hnd hck] at hkeq
        rcases hosRec with hdisj | hclear
        · simp only [List.any_eq_true] at hdisj
          rcases hdisj with ⟨⟨ks, rke⟩, hzip, hksOk⟩
          cases ks with
          | mapKey _ => cases hksOk
          | constAtom a =>
            have hcoord := zip_mem_eq_of_map_eq (f := m.evalKeySlot (mapKeyToVals k))
              (g := evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) envOut) hkeq.symm hzip
            simp only [evalKeySlot] at hcoord; simp only [Bool.or_eq_true] at hksOk
            rcases hksOk with hlit | hna
            · cases rke <;> try cases hlit
              rename_i b; exact (bne_iff_ne.mp hlit) (m.sem.atomVal_inj b a (Val.atom_inj hcoord.symm))
            · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hna
              rcases hna with ⟨⟨atD, fe, fa⟩, hnaMem, ⟨rfl, hsimp⟩, heq⟩
              have hne := (hfacts.2.2.2.2.1 atD fe fa hnaMem).2 hsimp
              rw [exprEqSimple_sound heq, ← hcoord] at hne; exact hne rfl
        · cases hnf : checkNonFreshWrite os (mapSteps os.mapId) <;> rw [hnf] at hclear
          · cases hclear
          · dsimp only at hclear
            cases hkm : os.keyMatch.mapM (evalKeySlotExpr _) <;> rw [hkm] at hclear
            · cases hclear
            · dsimp only at hclear
              rcases m.checkNonFreshWrite_sound hnf hmapStep with ⟨k0, hk0, hne0, _⟩
              rw [listExprEqSimple_sound hclear, m.evalKeySlotExpr_eval hkm, ← hk0] at hkeq
              have hvalsEq : mapKeyToVals (A := A) k = mapKeyToVals (A := A) k0 := by
                apply List.ext_getElem (by rw [mapKeyToVals_length k, mapKeyToVals_length k0])
                intro idx hi1 hi2
                have hallIdx := List.all_eq_true.mp hosWf idx (List.mem_range.mpr (by rwa [mapKeyToVals_length k] at hi1))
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
              exact absurd hfresh (mapKeyToVals_injective hvalsEq ▸ hne0)

private theorem checkProvMapStep_sound {s t : m.RState} {envOut : Env sizes A}
    {facts : StepFacts d FullVar MapId MsgSetId} {pm : ProvMapSpec MapId} {src : SourceSpec MsgSetId}
    {ms : MapStep d FullVar}
    (hpm_s : m.holdsProvMap s pm src) (hfacts : m.factsHold s envOut facts)
    (hsrc_at : m.ops.inv.sources[pm.sourceIdx]? = some src)
    (hpmStep : checkProvMapStep m.ops.inv facts pm ms = true)
    (hstep : m.evalMapStep s t envOut pm.mapId ms)
    (hmono : ∀ msid msg, Val.mem msg (s.msgs msid) → Val.mem msg (t.msgs msid)) :
    m.holdsProvMap t pm src := by
  unfold checkProvMapStep at hpmStep
  cases ms with
  | keep =>
    refine ⟨fun k => by rw [hstep]; exact hpm_s.1 k, fun k hact => ?_⟩
    rw [hstep] at hact ⊢
    rcases hpm_s.2 k hact with ⟨w, hw, hwt, hwk, hwv⟩
    exact ⟨w, hmono src.msid w hw, hwt, hwk, hwv⟩
  | setEntry _ _ => cases hpmStep
  | updateFields kes us just =>
    simp only [Bool.and_eq_true] at hpmStep
    rcases hpmStep with ⟨hndUs, hjOk⟩
    rcases hstep with ⟨k0, hk0, hup⟩
    let evalUs := m.evalFieldPairs s envOut us
    have hfstUs : evalUs.map Prod.fst = us.map Prod.fst := m.evalFieldPairs_fst ..
    refine ⟨fun k => ?_, fun k hact => ?_⟩
    · rw [hup k]; split
      · subst_vars; exact hasRecordFields_applyFieldUpdates m.sem.ops evalUs (hpm_s.1 k)
      · exact hpm_s.1 k
    · by_cases heqk : k = k0
      · subst heqk; simp only [hup k, ↓reduceIte] at hact ⊢
        cases just with
        | untouched =>
          have hall := List.all_eq_true.mp hjOk
          let tracked := pm.activeField :: pm.valField ::
            pm.keyBindings.filterMap (fun b => match b with | .entryField ef => some ef | .mapKey _ => none)
          have hnot_in : ∀ f, f ∈ tracked → f ∉ evalUs.map Prod.fst := fun f hf hmem => by
            rw [hfstUs] at hmem
            rcases List.mem_map.mp hmem with ⟨⟨f', e'⟩, hm', hf'⟩; dsimp only at hf'; subst hf'
            have hno := hall (f', e') hm'; simp only [Bool.not_eq_true'] at hno
            have hc : tracked.contains f' = true := List.elem_eq_true_of_mem hf
            dsimp only [tracked] at hc; rw [hno] at hc; cases hc
          have haf_nm := hnot_in pm.activeField (List.mem_cons_self ..)
          have hvf_nm := hnot_in pm.valField (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          rw [getField_applyFieldUpdates_not_mem m.sem.ops m.sem.atomVal_inj evalUs (hpm_s.1 k) haf_nm] at hact
          rcases hpm_s.2 k hact with ⟨w, hw, hwt, hwk, hwv⟩
          refine ⟨w, hmono src.msid w hw, hwt, ?_,
            by rw [getField_applyFieldUpdates_not_mem m.sem.ops m.sem.atomVal_inj evalUs (hpm_s.1 k) hvf_nm, hwv]⟩
          rw [hwk]
          exact List.map_congr_left fun kb hkb => by
            cases kb with
            | mapKey _ => rfl
            | entryField ef =>
              have hef_nm := hnot_in ef (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_filterMap.mpr ⟨.entryField ef, hkb, rfl⟩)))
              exact (getField_applyFieldUpdates_not_mem m.sem.ops m.sem.atomVal_inj evalUs (hpm_s.1 k) hef_nm).symm
        | resetSentinel =>
          simp only [Bool.and_eq_true] at hjOk; rcases hjOk with ⟨hafIn, hlu⟩
          have hmem_eval : (pm.activeField, Val.atom (m.sem.ops.atomVal pm.sentinelAtom)) ∈ evalUs :=
            List.mem_map.mpr ⟨(pm.activeField, Expr.atom pm.sentinelAtom), lookupFieldExpr_mem (lookupFieldExpr_atom_eq_true hlu), rfl⟩
          exact absurd (getField_applyFieldUpdates_mem m.sem.ops m.sem.atomVal_inj evalUs (hpm_s.1 k)
            (hfstUs ▸ listNodupNat_sound hndUs) (List.mem_of_elem_eq_true hafIn) hmem_eval) hact
        | fromSourceMsg bd =>
          rw [hsrc_at] at hjOk; dsimp only at hjOk
          simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hjOk
          rcases hjOk with ⟨_, hml, hmt, hlenKb, hkbAll, hvfIn, hvfLu⟩
          rcases m.factsHold_msg_witness hfacts hml hmt with ⟨hwMem, hwTag⟩
          let w := envOut (facts.depth - 1 - bd)
          have hfieldUp : ∀ {fid target : Nat}, pm.recordFields.contains fid = true →
              (match lookupFieldExpr us fid with | some ue => exprEqSimple ue (.fnApp (.localVar (facts.depth - 1 - bd)) (.atom target)) | none => false) = true →
              getField m.sem.ops w target = getField m.sem.ops (applyFieldUpdates m.sem.ops (s.maps pm.mapId k) evalUs) fid := by
            intro fid target hfin hlu
            have hmem_eval : (fid, evalExpr m.sem.ops (m.toEquivState s) (m.toEquivState s) envOut (.fnApp (.localVar (facts.depth - 1 - bd)) (.atom target))) ∈ evalUs :=
              List.mem_map.mpr ⟨(fid, _), lookupFieldExpr_mem (lookupFieldExpr_exprEqSimple_true hlu), rfl⟩
            rw [getField_applyFieldUpdates_mem m.sem.ops m.sem.atomVal_inj evalUs (hpm_s.1 k)
              (hfstUs ▸ listNodupNat_sound hndUs) (List.mem_of_elem_eq_true hfin) hmem_eval]; rfl
          refine ⟨w, hmono src.msid w hwMem, hwTag, ?_, hfieldUp hvfIn hvfLu⟩
          apply List.ext_getElem (by simp only [getFields, List.length_map, hlenKb])
          intro i hi1 hi2; simp only [getFields, List.getElem_map]
          have hiKb : i < pm.keyBindings.length := by simpa only [List.length_map] using hi2
          have hiSf : i < src.keyFields.length := by simpa only [getFields, List.length_map] using hi1
          have hpair := List.all_eq_true.mp hkbAll (pm.keyBindings[i]'hiKb, src.keyFields[i]'hiSf)
            (List.mem_iff_getElem.mpr ⟨i, by simp only [List.length_zip]; omega, by simp⟩)
          cases hkb_i : pm.keyBindings[i]'hiKb with
          | mapKey idx =>
            rw [hkb_i] at hpair; dsimp only at hpair
            cases hke_i : kes[idx]? <;> rw [hke_i] at hpair
            · cases hpair
            · simp only [evalMapKeyBinding, hk0, List.getD_eq_getElem?_getD, List.getElem?_map, hke_i,
                Option.map_some, Option.getD_some, exprEqSimple_sound hpair, evalExpr]; rfl
          | entryField ef =>
            rw [hkb_i] at hpair; simp only [Bool.and_eq_true] at hpair; exact hfieldUp hpair.1 hpair.2
      · simp only [hup k, heqk, ↓reduceIte] at hact ⊢
        rcases hpm_s.2 k hact with ⟨w, hw, hwt, hwk, hwv⟩
        exact ⟨w, hmono src.msid w hw, hwt, hwk, hwv⟩

private theorem checkDerivedRecAdd_sound {s t : m.RState} {envOut : Env sizes A}
    {facts : StepFacts d FullVar MapId MsgSetId} {dr : DerivedSpec MsgSetId} {src : SourceSpec MsgSetId}
    {r : RecAdd d FullVar} {j : DerivedAddJust d FullVar}
    (hv : m.valid s) (hfacts : m.factsHold s envOut facts)
    (hsrc_at : m.ops.inv.sources[dr.sourceIdx]? = some src)
    (hnd : listNodupNat (r.fields.map Prod.fst) = true)
    (hjOk : checkDerivedRecAdd m.ops.mapVar m.ops.inv facts dr.msid dr r j = true)
    (hmono : ∀ msid msg, Val.mem msg (s.msgs msid) → Val.mem msg (t.msgs msid))
    (htag : getField m.sem.ops (m.evalRecAddVal s envOut r) dr.tagField = Val.atom (m.sem.ops.atomVal dr.tagAtom))
    (hact : m.isActiveEntry (m.evalRecAddVal s envOut r) dr.activeField dr.sentinelAtom) :
    ∃ w, Val.mem w (t.msgs src.msid) ∧
      getField m.sem.ops w src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom) ∧
      getFields m.sem.ops w src.keyFields = getFields m.sem.ops (m.evalRecAddVal s envOut r) dr.keyFields ∧
      getField m.sem.ops w src.valField = getField m.sem.ops (m.evalRecAddVal s envOut r) dr.valField := by
  unfold checkDerivedRecAdd at hjOk
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hjOk
  cases j with
  | diffTag =>
    rcases lookupFieldExpr_atom_bne_true hjOk with ⟨_, hlu, hne⟩
    exact False.elim (m.recAdd_tag_ne_false hnd hlu hne htag)
  | inactiveSentinel =>
    cases haf : dr.activeField <;> cases hsa : dr.sentinelAtom <;> rw [haf, hsa] at hjOk <;> try cases hjOk
    have hgf := m.recAdd_getField (s := s) (env := envOut) hnd (lookupFieldExpr_atom_eq_true hjOk)
    unfold isActiveEntry at hact; rw [haf, hsa] at hact; exact absurd hgf hact
  | fromProvMap pmIdx kes =>
    dsimp only at hjOk
    cases hpmAt : m.ops.inv.provMaps[pmIdx]? <;> rw [hpmAt] at hjOk <;> try cases hjOk
    cases hck : collectFieldExprs r.fields dr.keyFields <;> rw [hck] at hjOk <;> try cases hjOk
    cases hluV : lookupFieldExpr r.fields dr.valField <;> rw [hluV] at hjOk <;> try cases hjOk
    rename_i pm _ _; dsimp only at hjOk
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq, and_assoc] at hjOk
    rcases hjOk with ⟨hsi, ⟨⟨atD, _, dkes⟩, hdomMem, rfl, hsimp, hdomEq⟩, hactMatch, hkeysMatch, hveEq⟩
    rcases (hfacts.2.2.2.2.2 atD pm.mapId dkes hdomMem).2 hsimp with ⟨k, hk⟩
    rw [listExprEqSimple_sound hdomEq] at hk
    have hpmAct : getField m.sem.ops (s.maps pm.mapId k) pm.activeField ≠ Val.atom (m.sem.ops.atomVal pm.sentinelAtom) := by
      cases haf : dr.activeField <;> cases hsa : dr.sentinelAtom <;> rw [haf, hsa] at hactMatch <;> try cases hactMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hactMatch; rcases hactMatch with ⟨rfl, hluA⟩
      unfold isActiveEntry at hact; rw [haf, hsa] at hact; dsimp only at hact
      have hgf := m.recAdd_getField (s := s) (env := envOut) hnd (lookupFieldExpr_exprEqSimple_true hluA)
      rw [m.eval_mapVar_field hk pm.activeField] at hgf; rwa [hgf] at hact
    rcases (hv.2.2.2.1 pm (List.mem_of_getElem? hpmAt) src (hsi ▸ hsrc_at)).2 k hpmAct with ⟨w, hw, hwt, hwk, hwv⟩
    refine ⟨w, hmono src.msid w hw, hwt, ?_, ?_⟩
    · cases hkb : pm.keyBindings.mapM (evalMapKeyBindingExpr (m.ops.mapVar pm.mapId) kes) <;> rw [hkb] at hkeysMatch
      · cases hkeysMatch
      · rw [hwk, m.recAdd_getFields hnd hck, listExprEqSimple_sound hkeysMatch, m.evalMapKeyBindingExpr_eval hk hkb]
    · have hgf := m.recAdd_getField (s := s) (env := envOut) hnd hluV
      rw [exprEqSimple_sound hveEq, m.eval_mapVar_field hk pm.valField] at hgf; rw [hwv]; exact hgf.symm
  | fromSourceMsg bd =>
    dsimp only at hjOk; rw [hsrc_at] at hjOk
    cases hck : collectFieldExprs r.fields dr.keyFields <;> rw [hck] at hjOk <;> try cases hjOk
    cases hluV : lookupFieldExpr r.fields dr.valField <;> rw [hluV] at hjOk <;> try cases hjOk
    dsimp only at hjOk; simp only [Bool.and_eq_true, and_assoc] at hjOk
    rcases hjOk with ⟨_, hml, hmt, hkEq, hvEq⟩
    rcases m.factsHold_msg_witness hfacts hml hmt with ⟨hwMem, hwTag⟩
    exact ⟨envOut (facts.depth - 1 - bd), hmono src.msid _ hwMem, hwTag,
      by rw [m.recAdd_getFields hnd hck, listExprEqSimple_sound hkEq, List.map_map]; rfl,
      by rw [m.recAdd_getField hnd hluV, exprEqSimple_sound hvEq]; rfl⟩

private theorem stepBranch_checkItems_some (b : StepB) :
    ∃ facts, checkStepItems m.ops.inv {} (m.ops.stepBranch b).items = some facts ∧
      m.ops.inv.oneShots.all (fun os => checkOneShotMapStepPreserved os ((m.ops.stepBranch b).mapSteps os.mapId)) = true ∧
      m.ops.inv.provMaps.all (fun pm => checkProvMapStep m.ops.inv facts pm ((m.ops.stepBranch b).mapSteps pm.mapId)) = true ∧
      m.allMsgs.all (fun msid => match (m.ops.stepBranch b).msgAdds msid with
        | none => true | some r => checkRecAdd m.ops.mapVar m.ops.inv facts (m.ops.stepBranch b).mapSteps msid r) = true := by
  have hvOps := m.opsValid; simp only [checkOpsValid, Bool.and_eq_true] at hvOps
  have hbOk := List.all_eq_true.mp hvOps.1.1.1.2 b (m.completeB b)
  unfold checkStepBranchValid at hbOk
  cases hci : checkStepItems m.ops.inv {} (m.ops.stepBranch b).items with
  | none => rw [hci] at hbOk; cases hbOk
  | some facts =>
    rw [hci] at hbOk; simp only [Bool.and_eq_true] at hbOk
    exact ⟨facts, rfl, hbOk.1.1, hbOk.1.2, hbOk.2⟩

theorem next_valid (s t : m.RState) (hv : m.valid s) (hn : m.rawConcrete.next s t) : m.valid t := by
  rcases hn with ⟨b, envOut, hitems, _, hmapSteps, hmsgSteps⟩
  have hvOps := m.opsValid
  simp only [checkOpsValid, checkInvWellFormed, Bool.and_eq_true] at hvOps
  rcases m.stepBranch_checkItems_some b with ⟨facts, hci, hosStepOk, hpmStepOk, hmsgsOk⟩
  have hfacts := m.evalStepItems_factsHold (m.factsHold_empty s emptyEnv) hci hitems
  have hmono : ∀ msid msg, Val.mem msg (s.msgs msid) → Val.mem msg (t.msgs msid) := fun msid msg hm => by
    rw [hmsgSteps msid, m.mem_evalMsgAdds_iff (hv.1 msid)]; exact Or.inl hm
  have hrecOf : ∀ msid r, (m.ops.stepBranch b).msgAdds msid = some r →
      checkRecAdd m.ops.mapVar m.ops.inv facts (m.ops.stepBranch b).mapSteps msid r = true := fun msid r hr => by
    have hmsOk := List.all_eq_true.mp hmsgsOk msid (m.completeMsgs msid); rwa [hr] at hmsOk
  refine ⟨fun msid => by rw [hmsgSteps msid]; cases (m.ops.stepBranch b).msgAdds msid; exact hv.1 msid; exact Val.isSet_cup (hv.1 msid) (Val.isSet_set _),
    ?_, ?_,
    fun pm hpm src hsrc_at => m.checkProvMapStep_sound (hv.2.2.2.1 pm hpm src hsrc_at) hfacts hsrc_at
      (List.all_eq_true.mp hpmStepOk pm hpm) (hmapSteps pm.mapId) hmono,
    ?_⟩
  · intro src hsrc_mem m1 m2 hm1 hm2 ht1 ht2 hk12
    rw [hmsgSteps src.msid, m.mem_evalMsgAdds_iff (hv.1 src.msid)] at hm1 hm2
    rcases List.getElem_of_mem hsrc_mem with ⟨srcIdx, hsrcLt, hsrcEq⟩
    have hsrcAt : m.ops.inv.sources[srcIdx]? = some src := by rw [List.getElem?_eq_getElem hsrcLt, hsrcEq]
    have habs : ∀ r, (m.ops.stepBranch b).msgAdds src.msid = some r →
        getField m.sem.ops (m.evalRecAddVal s envOut r) src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom) →
        ∀ old, Val.mem old (s.msgs src.msid) →
          getField m.sem.ops old src.tagField = Val.atom (m.sem.ops.atomVal src.tagAtom) →
          getFields m.sem.ops old src.keyFields ≠ getFields m.sem.ops (m.evalRecAddVal s envOut r) src.keyFields := by
      intro r hr hrtag
      have hrc := hrecOf src.msid r hr; unfold checkRecAdd at hrc; simp only [Bool.and_eq_true, beq_iff_eq] at hrc
      rcases hrc with ⟨⟨⟨⟨⟨hnd, hlen⟩, _⟩, hsrcAll⟩, _⟩, _⟩
      have hmem : (srcIdx, (src, r.srcJusts[srcIdx]'(hlen ▸ hsrcLt))) ∈
          (List.range m.ops.inv.sources.length).zip (m.ops.inv.sources.zip r.srcJusts) :=
        List.mem_iff_getElem.mpr ⟨srcIdx, by simp only [List.length_zip, List.length_range]; omega, by simp [hsrcEq]⟩
      exact m.checkSourceRecAdd_sound hv hfacts hsrcAt hnd (List.all_eq_true.mp hsrcAll _ hmem) hrtag
    rcases hm1 with h1 | ⟨r1, hr1, rfl⟩ <;> rcases hm2 with h2 | ⟨r2, hr2, rfl⟩
    · exact hv.2.1 src hsrc_mem m1 m2 h1 h2 ht1 ht2 hk12
    · exact absurd hk12 (habs r2 hr2 ht2 m1 h1 ht1)
    · exact absurd hk12.symm (habs r1 hr1 ht1 m2 h2 ht2)
    · rw [hr1] at hr2; injection hr2 with hrr; subst hrr; rfl
  · intro os hos_mem src hsrc_at k hfresh msg hmsg htag
    have hfresh_s := m.checkOneShotMapStepPreserved_sound (List.all_eq_true.mp hosStepOk os hos_mem) (hmapSteps os.mapId) k hfresh
    rw [hmsgSteps src.msid, m.mem_evalMsgAdds_iff (hv.1 src.msid)] at hmsg
    rcases hmsg with hold | ⟨r, hr, rfl⟩
    · exact hv.2.2.1 os hos_mem src hsrc_at k hfresh_s msg hold htag
    · have hrc := hrecOf src.msid r hr; unfold checkRecAdd at hrc; simp only [Bool.and_eq_true] at hrc
      rcases hrc with ⟨⟨⟨⟨⟨hnd, _⟩, _⟩, _⟩, hosAll⟩, _⟩
      have hosRec := List.all_eq_true.mp hosAll os hos_mem
      rw [hsrc_at] at hosRec; dsimp only at hosRec
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hosRec
      have hosWf := List.all_eq_true.mp hvOps.1.1.1.1.1.2.1.1 os hos_mem; simp only [Bool.and_eq_true] at hosWf
      exact m.checkOneShotRecAdd_sound hosWf.2 hfacts (hmapSteps os.mapId) hnd hosRec hfresh htag
  · intro dr hdr_mem src hsrc_at msg hmsg htag hact
    rw [hmsgSteps dr.msid, m.mem_evalMsgAdds_iff (hv.1 dr.msid)] at hmsg
    rcases hmsg with hold | ⟨r, hr, rfl⟩
    · rcases hv.2.2.2.2 dr hdr_mem src hsrc_at msg hold htag hact with ⟨w, hw, hwt, hwk, hwv⟩
      exact ⟨w, hmono src.msid w hw, hwt, hwk, hwv⟩
    · have hrc := hrecOf dr.msid r hr; unfold checkRecAdd at hrc; simp only [Bool.and_eq_true, beq_iff_eq] at hrc
      rcases hrc with ⟨⟨⟨⟨⟨hnd, _⟩, hlenDr⟩, _⟩, _⟩, hdrAll⟩
      rcases List.getElem_of_mem hdr_mem with ⟨drIdx, hdrLt, hdrEq⟩
      have hmem : (dr, r.drJusts[drIdx]'(hlenDr ▸ hdrLt)) ∈ m.ops.inv.derived.zip r.drJusts :=
        List.mem_iff_getElem.mpr ⟨drIdx, by simp only [List.length_zip]; omega, by simp [hdrEq]⟩
      exact m.checkDerivedRecAdd_sound hv hfacts hsrc_at hnd (List.all_eq_true.mp hdrAll _ hmem) hmono htag hact

/-! ### Section 12: Orbit Quotient, ValidRestriction Bridge & Constrained Certificates -/

private theorem evalMapInit_rename (p : GroupPerm sizes) (s : m.RState) (env : Env sizes A)
    (mid : MapId) (mi : MapInit d FullVar) :
    m.evalMapInit (m.renameFD p s) (renameEnv p env) mid mi ↔ m.evalMapInit s env mid mi :=
  iff_of_rename_imp
    (fun q (x : m.RState × Env sizes A) => (m.renameFD q x.1, renameEnv q x.2))
    (fun q ⟨x, e⟩ => Prod.ext (m.renameFD_inverse q x) (renameEnv_inverse q e))
    (fun x => m.evalMapInit x.1 x.2 mid mi)
    (fun q ⟨x, e⟩ h => by
      unfold evalMapInit at h ⊢
      cases mi with
      | expr _ =>
        dsimp only at h ⊢; intro k
        change renameVal q (x.maps mid (renameMapKey q.inverse k)) = _
        rw [h (renameMapKey q.inverse k), m.toEquivState_rename, ← evalExpr_equivariant, renameEnv_pushList,
          ← mapKeyToVals_rename, renameMapKey_right]
      | constRec _ =>
        dsimp only at h ⊢; intro k
        change renameVal q (x.maps mid (renameMapKey q.inverse k)) = _
        rw [h (renameMapKey q.inverse k), Val.rename_fn, List.map_map, m.toEquivState_rename]
        congr 1; exact List.map_congr_left fun ⟨_, _⟩ _ => by
          simp only [Function.comp_def, Val.rename_atom]
          rw [← evalExpr_equivariant, renameEnv_pushList, ← mapKeyToVals_rename, renameMapKey_right])
    p (s, env)

private theorem evalMapStep_pointwise_rename (q : GroupPerm sizes) {x y : m.RState} {e : Env sizes A}
    {mid : MapId} {kes : List (Expr d FullVar)} {k : MapKey sizes (m.ops.mapSchema mid).keyGroups}
    {v : Val sizes A} (v' : MapKey sizes (m.ops.mapSchema mid).keyGroups → Val sizes A)
    (hv : renameVal q v = v' (renameMapKey q k))
    (hk : mapKeyToVals k = kes.map (evalExpr m.sem.ops (m.toEquivState x) (m.toEquivState x) e))
    (hup : ∀ k', y.maps mid k' = @ite _ (k' = k) (Classical.propDecidable _) v (x.maps mid k')) :
    ∃ k1 : MapKey sizes (m.ops.mapSchema mid).keyGroups,
      mapKeyToVals k1 = kes.map (evalExpr m.sem.ops (m.toEquivState (m.renameFD q x)) (m.toEquivState (m.renameFD q x)) (renameEnv q e)) ∧
      ∀ k', (m.renameFD q y).maps mid k' = @ite _ (k' = k1) (Classical.propDecidable _) (v' k1) ((m.renameFD q x).maps mid k') := by
  refine ⟨renameMapKey q k, by rw [m.evalExpr_map_rename, mapKeyToVals_rename, hk], fun k' => ?_⟩
  change renameVal q (y.maps mid (renameMapKey q.inverse k')) = _
  rw [hup (renameMapKey q.inverse k')]
  by_cases he : k' = renameMapKey q k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((renameMapKey_eq_iff q k' k).mp he)), ite_eq_left_of_eq_true _ _ (eq_true he), hv]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt (renameMapKey_eq_iff q k' k).mpr he)), ite_eq_right_of_eq_false _ _ (eq_false he)]; rfl

private theorem evalMapStep_rename (p : GroupPerm sizes) (s t : m.RState) (env : Env sizes A)
    (mid : MapId) (ms : MapStep d FullVar) :
    m.evalMapStep (m.renameFD p s) (m.renameFD p t) (renameEnv p env) mid ms ↔
      m.evalMapStep s t env mid ms :=
  iff_of_rename_imp
    (fun q (x : m.RState × m.RState × Env sizes A) => (m.renameFD q x.1, m.renameFD q x.2.1, renameEnv q x.2.2))
    (fun q ⟨x, y, e⟩ => Prod.ext (m.renameFD_inverse q x) (Prod.ext (m.renameFD_inverse q y) (renameEnv_inverse q e)))
    (fun x => m.evalMapStep x.1 x.2.1 x.2.2 mid ms)
    (fun q ⟨x, y, e⟩ h => by
      unfold evalMapStep at h ⊢
      cases ms with
      | keep => funext k; change renameVal q (y.maps mid _) = renameVal q (x.maps mid _); rw [h]
      | setEntry _ valE =>
        dsimp only at h ⊢; rcases h with ⟨k, hk, hup⟩
        exact m.evalMapStep_pointwise_rename q
          (fun _ => evalExpr m.sem.ops (m.toEquivState (m.renameFD q x)) (m.toEquivState (m.renameFD q x)) (renameEnv q e) valE)
          (by rw [m.toEquivState_rename, ← evalExpr_equivariant]) hk hup
      | updateFields _ us _ =>
        dsimp only at h ⊢; rcases h with ⟨k, hk, hup⟩
        have hus : m.evalFieldPairs (m.renameFD q x) (renameEnv q e) us =
            (m.evalFieldPairs x e us).map (fun fv => (fv.1, renameVal q fv.2)) := by
          dsimp only [evalFieldPairs]; rw [m.toEquivState_rename, List.map_map]
          exact List.map_congr_left fun ⟨_, _⟩ _ => by simp only [Function.comp_def, evalExpr_equivariant]
        exact m.evalMapStep_pointwise_rename q
          (fun k1 => applyFieldUpdates m.sem.ops ((m.renameFD q x).maps mid k1) (m.evalFieldPairs (m.renameFD q x) (renameEnv q e) us))
          (by change renameVal q (applyFieldUpdates m.sem.ops (x.maps mid k) (m.evalFieldPairs x e us)) =
                applyFieldUpdates m.sem.ops (renameVal q (x.maps mid (renameMapKey q.inverse (renameMapKey q k))))
                  (m.evalFieldPairs (m.renameFD q x) (renameEnv q e) us)
              rw [renameMapKey_left, hus, applyFieldUpdates_rename]) hk hup)
    p (s, t, env)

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
          (m.toEquivState (m.renameFD p s)) (renameEnv p env) e)))]) = _
    rw [m.toEquivState_rename, ← Val.cup_rename]
    congr 1; rw [Val.rename_set, List.map_singleton, Val.rename_fn, List.map_map]
    congr 1; congr 1; congr 1
    exact List.map_congr_left fun ⟨_, _⟩ _ => by simp only [Function.comp_def, Val.rename_atom, evalExpr_equivariant]

theorem init_rename (p : GroupPerm sizes) (s : m.RState) :
    m.rawConcrete.initial (m.renameFD p s) ↔ m.rawConcrete.initial s :=
  iff_of_rename_imp m.renameFD m.renameFD_inverse m.rawConcrete.initial (fun q x ⟨ib, ws, hb, hg, hmi, hmsgs⟩ =>
    ⟨ib, ws.map (renameVal q),
      by rw [m.toEquivState_rename, ← renameEnv_empty q]
         exact (evalBounds_equivariant q m.sem.ops _ _ emptyEnv _ ws).mpr hb,
      by rw [m.toEquivState_rename, ← renameEnv_empty q, ← renameEnv_pushList]
         exact (evalForm_equivariant q m.sem.ops _ _ (pushList emptyEnv ws) _).mpr hg,
      fun mid => by rw [← renameEnv_empty q, ← renameEnv_pushList]; exact (m.evalMapInit_rename q x _ mid _).mpr (hmi mid),
      fun msid => by change renameVal q (x.msgs msid) = Val.set []; rw [hmsgs msid, Val.rename_set]; rfl⟩) p s

theorem next_rename_imp (p : GroupPerm sizes) (s t : m.RState) (hv : m.valid s)
    (hn : m.rawConcrete.next s t) : m.rawConcrete.next (m.renameFD p s) (m.renameFD p t) := by
  rcases hn with ⟨b, envOut, hitems, hcore, hmaps, hmsgs⟩
  rcases m.stepBranch_checkItems_some b with ⟨_, hci, _, _, _⟩
  refine ⟨b, renameEnv p envOut,
    by rw [← renameEnv_empty p]; exact m.evalStepItems_rename_imp p s hv (m.factsHold_empty s emptyEnv) hci hitems,
    by rw [m.toEquivState_rename, m.toEquivState_rename]; exact (evalForm_equivariant p m.sem.ops _ _ envOut _).mpr hcore,
    fun mid => (m.evalMapStep_rename p s t envOut mid _).mpr (hmaps mid),
    fun msid => by change renameVal p (t.msgs msid) = _; rw [hmsgs msid, m.evalMsgAdds_rename]⟩

theorem branchHasError_rename_imp (p : GroupPerm sizes) (b : StepB) (s : m.RState)
    (hv : m.valid s) (herr : m.branchHasError b s) :
    m.branchHasError b (m.renameFD p s) := by
  rcases m.stepBranch_checkItems_some b with ⟨_, hci, _, _, _⟩
  unfold branchHasError; rw [← renameEnv_empty p]
  exact m.stepItemsError_rename_imp p s hv (m.factsHold_empty s emptyEnv) hci herr

private theorem evalObsChoices_rename (p : GroupPerm sizes) (s : m.RState) (hv : m.valid s) :
    ∀ {choices : List (KeyedChooseSite d FullVar MsgSetId)} {env : Env sizes A}
      {facts : StepFacts d FullVar MapId MsgSetId} {form : Form d FullVar},
      m.factsHold s env facts →
      checkObsSpecValid m.ops.inv facts choices = true →
      (m.evalObsChoices (m.renameFD p s) (renameEnv p env) choices form ↔ m.evalObsChoices s env choices form)
  | [], env, _, form, _, _ => by
    unfold evalObsChoices; rw [m.toEquivState_rename]
    exact evalForm_equivariant p m.sem.ops _ _ env form
  | site :: _, env, facts, _, hf, hc => by
    simp only [checkObsSpecValid, Bool.and_eq_true] at hc
    unfold evalObsChoices
    rw [m.evalChooseSite_equivariant p s env facts site hv hf hc.1]
    cases hcs : m.evalChooseSite s env site with
    | none => exact Iff.rfl
    | some v =>
      simp only [Option.map_some]; rw [← renameEnv_push]
      exact evalObsChoices_rename p s hv (m.factsHold_push hf v) hc.2

private theorem evalObs_rename (p : GroupPerm sizes) (s : m.RState) (hv : m.valid s)
    (obs : ObsSpec d FullVar MsgSetId) (hok : checkObsSpecValid m.ops.inv {} obs.choices = true) :
    m.evalObs (m.renameFD p s) obs ↔ m.evalObs s obs := by
  unfold evalObs; rw [← renameEnv_empty p]
  exact m.evalObsChoices_rename p s hv (m.factsHold_empty s emptyEnv) hok

theorem safe_rename (p : GroupPerm sizes) (s : m.RState) (hv : m.valid s) :
    m.rawConcrete.safe (m.renameFD p s) ↔ m.rawConcrete.safe s := by
  have hvOps := m.opsValid; simp only [checkOpsValid, Bool.and_eq_true] at hvOps
  exact and_congr (m.evalObs_rename p s hv _ hvOps.1.1.2)
    ⟨fun h b herr => h b (m.branchHasError_rename_imp p b s hv herr),
     fun h b herr => h b (by
       have h' := m.branchHasError_rename_imp p.inverse b (m.renameFD p s) (m.valid_rename p s hv) herr
       rwa [m.renameFD_inverse] at h')⟩

def rawConstrained : ConstrainedSystem m.RState where
  toSystem := m.rawConcrete
  initSafe s := m.evalObs s m.ops.initObservation
  constraint s := m.evalObs s m.ops.constraintTest
  actionConstraint s t := evalForm m.sem.ops (m.toEquivState s) (m.toEquivState t) emptyEnv m.ops.actionConstraintForm
  actionSafe s t := evalForm m.sem.ops (m.toEquivState s) (m.toEquivState t) emptyEnv m.ops.actionObsForm

theorem initSafe_rename (p : GroupPerm sizes) (s : m.RState) (hv : m.valid s) :
    m.rawConstrained.initSafe (m.renameFD p s) ↔ m.rawConstrained.initSafe s := by
  have hvOps := m.opsValid; simp only [checkOpsValid, Bool.and_eq_true] at hvOps
  exact m.evalObs_rename p s hv _ hvOps.1.2

theorem constraint_rename (p : GroupPerm sizes) (s : m.RState) (hv : m.valid s) :
    m.rawConstrained.constraint (m.renameFD p s) ↔ m.rawConstrained.constraint s := by
  have hvOps := m.opsValid; simp only [checkOpsValid, Bool.and_eq_true] at hvOps
  exact m.evalObs_rename p s hv _ hvOps.2

theorem actionConstraint_rename (p : GroupPerm sizes) (s t : m.RState) :
    m.rawConstrained.actionConstraint (m.renameFD p s) (m.renameFD p t) ↔
      m.rawConstrained.actionConstraint s t := by
  unfold rawConstrained; dsimp only
  rw [m.toEquivState_rename, m.toEquivState_rename, ← renameEnv_empty p]
  exact evalForm_equivariant p m.sem.ops _ _ emptyEnv m.ops.actionConstraintForm

theorem actionSafe_rename (p : GroupPerm sizes) (s t : m.RState) :
    m.rawConstrained.actionSafe (m.renameFD p s) (m.renameFD p t) ↔
      m.rawConstrained.actionSafe s t := by
  unfold rawConstrained; dsimp only
  rw [m.toEquivState_rename, m.toEquivState_rename, ← renameEnv_empty p]
  exact evalForm_equivariant p m.sem.ops _ _ emptyEnv m.ops.actionObsForm

-- Validated concrete system, shared `OrbitQuotient`, and bridge back to unrestricted `rawConcrete`.
abbrev ValidState := { st : m.RState // m.valid st }

def renameValid (p : GroupPerm sizes) (s : m.ValidState) : m.ValidState :=
  ⟨m.renameFD p s.val, m.valid_rename p s.val s.property⟩

def validConcrete : System m.ValidState :=
  ChooseSymPrelude.restrictSystem m.rawConcrete m.valid

def validConstrained : ConstrainedSystem m.ValidState :=
  ChooseSymPrelude.restrictConstrained m.rawConstrained m.valid

def orbitQuotient : OrbitQuotient sizes m.ValidState where
  subgroup := PermSubgroup.full sizes
  system := m.validConstrained
  rename := m.renameValid
  rename_identity := fun s => Subtype.ext (m.renameFD_identity s.val)
  rename_then := fun p q s => Subtype.ext (m.renameFD_then p q s.val)
  rename_inverse := fun p s => Subtype.ext (m.renameFD_inverse p s.val)
  next_rename := fun p _ s t h => m.next_rename_imp p s.val t.val s.property h
  safe_rename := fun p _ s => m.safe_rename p s.val s.property
  initSafe_rename := fun p _ s => m.initSafe_rename p s.val s.property
  constraint_rename := fun p _ s => m.constraint_rename p s.val s.property
  actionConstraint_rename := fun p _ s t => m.actionConstraint_rename p s.val t.val
  actionSafe_rename := fun p _ s t => m.actionSafe_rename p s.val t.val

def Orbit (s t : m.ValidState) : Prop :=
  ∃ p : GroupPerm sizes, m.renameFD p s.val = t.val

def project (s : m.ValidState) : Quotient m.orbitQuotient.setoid :=
  m.orbitQuotient.symProject s

def reduced : System (Quotient m.orbitQuotient.setoid) :=
  m.orbitQuotient.reduced

theorem certificate : Certificate m.validConcrete m.reduced m.project :=
  m.orbitQuotient.symmetry_certificate

def constrainedReduced : ConstrainedSystem (Quotient m.orbitQuotient.setoid) :=
  m.orbitQuotient.constrainedReduced

theorem constrained_certificate :
    ConstrainedCertificate m.validConstrained m.constrainedReduced m.project :=
  m.orbitQuotient.symmetry_constrained_certificate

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
  m.raw_safety_iff.trans m.orbitQuotient.optimization_correct

theorem specification_correct :
    (∀ st : m.RState, Reachable (withStuttering m.rawConcrete) st → m.rawConcrete.safe st) ↔
    (∀ a, Reachable (withStuttering m.reduced) a → m.reduced.safe a) := by
  simpa only [stuttering_reachable_iff] using m.optimization_correct

theorem counterexample_lifts {a} (ha : Reachable m.reduced a) (bad : ¬ m.reduced.safe a) :
    ∃ s : m.ValidState, Reachable m.rawConcrete s.val ∧ m.project s = a ∧ ¬ m.rawConcrete.safe s.val := by
  obtain ⟨s, hs, hp, hbad⟩ := m.orbitQuotient.counterexample_lifts ha bad
  exact ⟨s, (m.reachable_validConcrete_iff s).mp hs, hp, hbad⟩

theorem deadlock_preserved (s : m.ValidState) :
    (¬ ∃ t : m.RState, m.rawConcrete.next s.val t) ↔ (¬ ∃ a, m.reduced.next (m.project s) a) :=
  ⟨fun hno => (m.orbitQuotient.deadlock_preserved s).mp (fun ⟨t, ht⟩ => hno ⟨t.val, ht⟩),
   fun hno ⟨t, ht⟩ => (m.orbitQuotient.deadlock_preserved s).mpr hno ⟨⟨t, m.next_valid s.val t s.property ht⟩, ht⟩⟩

theorem orbit_key_equivalent (s t : m.ValidState) :
    m.project s = m.project t ↔ m.Orbit s t :=
  (m.orbitQuotient.orbit_key_equivalent s t).trans
    ⟨fun ⟨p, _, hp⟩ => ⟨p, congrArg Subtype.val hp⟩,
     fun ⟨p, hp⟩ => ⟨p, trivial, Subtype.ext hp⟩⟩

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


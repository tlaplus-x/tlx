/- Connected Konnov–Widder sender-anonymous message-counting certificate
(`TlxOptimization.MessageCountRule`) over `Rules.lean`, `PipelineCertificate.lean`,
`FiniteBagPrelude.lean`, `TemporalLogic.lean`, and `TemporalProjection.lean`.

Projects a concrete subset buffer `R : Idx → Elem → Bool` (either scalar
`Idx = Unit` or indexed `Idx = Fin IdxCount`) paired with a pool
`pool : Core → Elem → Bool` to per-bucket tag counts
`countOf univ tagOf R : Idx → Tag → Nat` whenever:
- `Init` establishes `∀ i, subset (R i) (pool c)` (`empty`, `eqPool`, `subsetPool`),
- every `Next` branch satisfies `stepOk (stepBuf sb) (poolMono sb) = true`
  (requiring `pool c ⊆ pool d` on every non-`resetAll` branch),
- all observations, constraints, state/action atoms, and fairness actions depend
  on `R` only through `countOf univ tagOf R`, and any bare-buffer fairness or
  action-atom subscript satisfies `stepBufPreservesBufEq`.

Exposes `stepBufReducedRel` cleanly for reuse by composed symmetry certificates
and proves safety, constrained safety, counterexample lifting, deadlock
preservation, LTL temporal equivalence, and 2-round periodic concrete lasso
lifting via `TemporalProjectionRule.TemporalProjection`. -/
set_option autoImplicit false
namespace TlxOptimization.MessageCountRule
open TlxOptimization PipelineRule FiniteBag TemporalProjectionRule
noncomputable section

/-- Initialization shape of a subset buffer relative to the initial pool. -/
inductive InitBufKind where
  | empty
  | eqPool
  | subsetPool
  deriving DecidableEq, Repr

/-- Target set shape for `resetIdx` and `resetAll` buffer transitions. -/
inductive ResetMode where
  | empty
  | eqPool
  | subsetPool
  deriving DecidableEq, Repr

/-- Per-branch concrete and reduced buffer update classification. -/
inductive StepBufKind where
  | frame
  | insertFresh (fromPost : Bool := false)
  | insertAny (fromPost : Bool := false)
  | insertSubset (fromPost : Bool := false)
  | resetIdx (mode : ResetMode)
  | resetAll (mode : ResetMode)
  | invalid
  deriving DecidableEq, Repr

/-- Bare-buffer subscript dependency for `<<A>>_sub` / `WF_sub(A)` / `SF_sub(A)`. -/
inductive BufSubKind (Idx : Type) where
  | none
  | whole
  | indices (ixs : List Idx)
  deriving DecidableEq, Repr

def BufSubKind.isActive {Idx : Type} : BufSubKind Idx → Bool
  | .none => false
  | .whole => true
  | .indices ixs => !ixs.isEmpty

/-- Decidable branch-table soundness gate: every non-`resetAll` branch must
preserve pool monotonicity (`pool c ⊆ pool d`), and `.invalid` is refused. -/
def stepOk (kind : StepBufKind) (mono : Bool) : Bool :=
  match kind with
  | .resetAll _ => true
  | .invalid => false
  | _ => mono

/-- Whether a buffer step guarantees `post i = pre i ↔ countOf post i = countOf pre i`
on every coordinate `i` from any valid state (`pre i ⊆ pool c`). -/
def stepBufPreservesBufEq (kind : StepBufKind) (mono : Bool) : Bool :=
  match kind with
  | .frame => true
  | .insertFresh _ => true
  | .insertAny _ => true
  | .insertSubset _ => true
  | .resetIdx .empty => true
  | .resetIdx .eqPool => mono
  | .resetIdx .subsetPool => false
  | .resetAll .empty => true
  | .resetAll .eqPool => mono
  | .resetAll .subsetPool => false
  | .invalid => false

/-- Per-index bucket-count projection of a concrete buffer `buf`. -/
def countOf {Idx Tag Elem : Type} [DecidableEq Tag]
    (U : List Elem) (tagOf : Elem → Tag) (buf : Idx → Elem → Bool) : Idx → Tag → Nat :=
  fun i k => bucketCount U tagOf (buf i) k

/-- Concrete initialization relation for a subset buffer. -/
def initBufConcreteRel {Idx Elem : Type}
    (kind : InitBufKind) (pool : Elem → Bool) (buf : Idx → Elem → Bool) : Prop :=
  match kind with
  | .empty => ∀ i, buf i = emptySet
  | .eqPool => ∀ i, buf i = pool
  | .subsetPool => ∀ i, subset (buf i) pool

/-- Reduced initialization relation over per-bucket tag counts. -/
def initBufReducedRel {Idx Tag : Type}
    (kind : InitBufKind) (poolCount : Tag → Nat) (counts : Idx → Tag → Nat) : Prop :=
  match kind with
  | .empty => ∀ i t, counts i t = 0
  | .eqPool => ∀ i t, counts i t = poolCount t
  | .subsetPool => ∀ i t, counts i t ≤ poolCount t

/-- Concrete per-branch buffer step relation. -/
def stepBufConcreteRel {Idx Tag Elem : Type} [DecidableEq Idx] [DecidableEq Tag] [DecidableEq Elem]
    (tagOf : Elem → Tag) (kind : StepBufKind) (poolPre poolPost : Elem → Bool)
    (ix : Idx) (k : Tag) (subsetMask : Tag → Bool)
    (pre post : Idx → Elem → Bool) : Prop :=
  match kind with
  | .frame => post = pre
  | .insertFresh fromPost =>
      let src := if fromPost then poolPost else poolPre
      (∃ m : Elem, src m = true ∧ pre ix m = false ∧ tagOf m = k ∧ post ix = insertElem m (pre ix)) ∧
      ∀ j, j ≠ ix → post j = pre j
  | .insertAny fromPost =>
      let src := if fromPost then poolPost else poolPre
      (∃ m : Elem, src m = true ∧ tagOf m = k ∧ post ix = insertElem m (pre ix)) ∧
      ∀ j, j ≠ ix → post j = pre j
  | .insertSubset fromPost =>
      let src := if fromPost then poolPost else poolPre
      subset (pre ix) (post ix) ∧
      (∀ e, post ix e = true → pre ix e = true ∨ (src e = true ∧ subsetMask (tagOf e) = true)) ∧
      ∀ j, j ≠ ix → post j = pre j
  | .resetIdx mode =>
      (match mode with
       | .empty => post ix = emptySet
       | .eqPool => post ix = poolPost
       | .subsetPool => subset (post ix) poolPost) ∧
      ∀ j, j ≠ ix → post j = pre j
  | .resetAll mode =>
      match mode with
      | .empty => ∀ j, post j = emptySet
      | .eqPool => ∀ j, post j = poolPost
      | .subsetPool => ∀ j, subset (post j) poolPost
  | .invalid => False

/-- Reduced per-branch buffer step relation over per-bucket tag counts, shared
with downstream symmetry composition certificates. -/
def stepBufReducedRel {Idx Tag : Type} [DecidableEq Idx] [DecidableEq Tag]
    (kind : StepBufKind) (poolPreCount poolPostCount : Tag → Nat)
    (ix : Idx) (k : Tag) (subsetMask : Tag → Bool)
    (pre post : Idx → Tag → Nat) : Prop :=
  match kind with
  | .frame => post = pre
  | .insertFresh fromPost =>
      let src := if fromPost then poolPostCount else poolPreCount
      pre ix k < src k ∧
      post ix = incBucket (pre ix) k ∧
      ∀ j, j ≠ ix → post j = pre j
  | .insertAny fromPost =>
      let src := if fromPost then poolPostCount else poolPreCount
      ((0 < pre ix k ∧ post ix = pre ix) ∨
       (pre ix k < src k ∧ post ix = incBucket (pre ix) k)) ∧
      ∀ j, j ≠ ix → post j = pre j
  | .insertSubset fromPost =>
      let src := if fromPost then poolPostCount else poolPreCount
      (∀ t, pre ix t ≤ post ix t ∧
        (if subsetMask t then post ix t ≤ src t else post ix t = pre ix t)) ∧
      ∀ j, j ≠ ix → post j = pre j
  | .resetIdx mode =>
      (match mode with
       | .empty => ∀ t, post ix t = 0
       | .eqPool => ∀ t, post ix t = poolPostCount t
       | .subsetPool => ∀ t, post ix t ≤ poolPostCount t) ∧
      ∀ j, j ≠ ix → post j = pre j
  | .resetAll mode =>
      match mode with
      | .empty => ∀ j t, post j t = 0
      | .eqPool => ∀ j t, post j t = poolPostCount t
      | .subsetPool => ∀ j t, post j t ≤ poolPostCount t
  | .invalid => False

/-- A per-coordinate buffer transformer is monotone-increasing or constant
(independent of the previous buffer contents). Closed under composition. -/
def IsMonoOrConst {Elem : Type} (f : (Elem → Bool) → (Elem → Bool)) : Prop :=
  (∀ r, subset r (f r)) ∨ (∃ v, ∀ r, f r = v)

theorem isMonoOrConst_id {Elem : Type} : IsMonoOrConst (fun r : Elem → Bool => r) :=
  Or.inl fun r => subset_refl r

theorem isMonoOrConst_comp {Elem : Type} {f g : (Elem → Bool) → (Elem → Bool)}
    (hf : IsMonoOrConst f) (hg : IsMonoOrConst g) :
    IsMonoOrConst (fun r => g (f r)) := by
  rcases hg with hgmono | ⟨v, hv⟩
  · rcases hf with hfmono | ⟨u, hu⟩
    · exact Or.inl fun r => subset_trans (hfmono r) (hgmono (f r))
    · exact Or.inr ⟨g u, fun r => congrArg g (hu r)⟩
  · exact Or.inr ⟨v, fun r => hv (f r)⟩

/-- Deterministic single-coordinate lifter used by both `step_backward_rel` and
2-round periodic concrete lasso closure. -/
def liftCoord {Idx Tag Elem : Type} [DecidableEq Idx] [DecidableEq Tag] [DecidableEq Elem]
    (U : List Elem) (tagOf : Elem → Tag) (kind : StepBufKind)
    (poolPre poolPost : Elem → Bool) (ix : Idx) (k : Tag) (subsetMask : Tag → Bool)
    (preC postC : Idx → Tag → Nat) (j : Idx) (r : Elem → Bool) : Elem → Bool :=
  match kind with
  | .frame => r
  | .insertFresh fromPost =>
      if j = ix then
        let src := if fromPost then poolPost else poolPre
        match firstFresh U tagOf src r k with
        | some m => insertElem m r
        | none => r
      else r
  | .insertAny fromPost =>
      if j = ix then
        if postC ix k = preC ix k then r
        else
          let src := if fromPost then poolPost else poolPre
          match firstFresh U tagOf src r k with
          | some m => insertElem m r
          | none => r
      else r
  | .insertSubset fromPost =>
      if j = ix then
        let src := if fromPost then poolPost else poolPre
        let allowed := fun e => diffSet src r e && subsetMask (tagOf e)
        unionSet r (canonicalSubset U tagOf allowed (fun t => postC ix t - bucketCount U tagOf r t))
      else r
  | .resetIdx _ =>
      if j = ix then canonicalSubset U tagOf poolPost (postC ix) else r
  | .resetAll _ =>
      canonicalSubset U tagOf poolPost (postC j)
  | .invalid => r

theorem liftCoord_isMonoOrConst {Idx Tag Elem : Type} [DecidableEq Idx] [DecidableEq Tag] [DecidableEq Elem]
    (U : List Elem) (tagOf : Elem → Tag) (kind : StepBufKind)
    (poolPre poolPost : Elem → Bool) (ix : Idx) (k : Tag) (subsetMask : Tag → Bool)
    (preC postC : Idx → Tag → Nat) (j : Idx) :
    IsMonoOrConst (liftCoord U tagOf kind poolPre poolPost ix k subsetMask preC postC j) := by
  cases kind with
  | frame => exact isMonoOrConst_id
  | insertFresh fromPost =>
    refine Or.inl fun r => ?_
    dsimp only [liftCoord]
    by_cases hj : j = ix
    · simp only [hj, ↓reduceIte]
      cases firstFresh U tagOf (if fromPost then poolPost else poolPre) r k with
      | none => exact subset_refl r
      | some m => exact subset_insertElem m r
    · simp only [hj, ↓reduceIte]
      exact subset_refl r
  | insertAny fromPost =>
    refine Or.inl fun r => ?_
    dsimp only [liftCoord]
    by_cases hj : j = ix
    · simp only [hj, ↓reduceIte]
      by_cases hsame : postC ix k = preC ix k
      · simp only [hsame, ↓reduceIte]; exact subset_refl r
      · simp only [hsame, ↓reduceIte]
        cases firstFresh U tagOf (if fromPost then poolPost else poolPre) r k with
        | none => exact subset_refl r
        | some m => exact subset_insertElem m r
    · simp only [hj, ↓reduceIte]
      exact subset_refl r
  | insertSubset fromPost =>
    refine Or.inl fun r => ?_
    dsimp only [liftCoord]
    by_cases hj : j = ix
    · simp only [hj, ↓reduceIte]
      exact subset_unionSet_left r _
    · simp only [hj, ↓reduceIte]
      exact subset_refl r
  | resetIdx mode =>
    by_cases hj : j = ix
    · refine Or.inr ⟨canonicalSubset U tagOf poolPost (postC ix), fun r => ?_⟩
      simp [liftCoord, hj]
    · refine Or.inl fun r => ?_
      simp only [liftCoord, hj, ↓reduceIte]
      exact subset_refl r
  | resetAll mode =>
    exact Or.inr ⟨canonicalSubset U tagOf poolPost (postC j), fun _ => rfl⟩
  | invalid => exact isMonoOrConst_id

private theorem bucketCount_ite {α β : Type} [DecidableEq β]
    (U : List α) (tag : α → β) (b : Bool) (A B : α → Bool) (k : β) :
    (if b = true then bucketCount U tag A else bucketCount U tag B) k =
      bucketCount U tag (if b = true then A else B) k := by
  cases b <;> rfl

private theorem canonicalSubset_zero {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : List α) (tag : α → β) (B : α → Bool) (c : β → Nat) (hzero : ∀ k, c k = 0) :
    canonicalSubset U tag B c = emptySet := by
  funext x
  simp [canonicalSubset, hzero (tag x), emptySet]

private theorem canonicalSubset_full {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : List α) (tag : α → β) (hnd : U.Nodup) (hcomplete : ∀ x : α, x ∈ U)
    (B : α → Bool) (c : β → Nat) (hfull : ∀ k, c k = bucketCount U tag B k) :
    canonicalSubset U tag B c = B := by
  refine eq_of_subset_of_bucketCount_eq U tag hcomplete (canonicalSubset_subset U tag B c) fun k => ?_
  rw [canonicalSubset_bucketCount U tag hnd hcomplete B c (fun t => Nat.le_of_eq (hfull t)) k, hfull k]

/-- Coordinate-level backward lifting proof for `liftCoord`. -/
theorem coord_lift_exists {Idx Tag Elem : Type} [DecidableEq Idx] [DecidableEq Tag] [DecidableEq Elem]
    (U : List Elem) (tagOf : Elem → Tag) (hnd : U.Nodup) (hcomplete : ∀ e : Elem, e ∈ U)
    (kind : StepBufKind) (mono : Bool) (hok : stepOk kind mono = true)
    (poolPre poolPost : Elem → Bool) (hmono : mono = true → subset poolPre poolPost)
    (ix : Idx) (k : Tag) (subsetMask : Tag → Bool)
    (pre : Idx → Elem → Bool) (hvalid : ∀ i, subset (pre i) poolPre)
    (postC : Idx → Tag → Nat)
    (hred : stepBufReducedRel kind (bucketCount U tagOf poolPre) (bucketCount U tagOf poolPost)
      ix k subsetMask (countOf U tagOf pre) postC) :
    let post := fun j => liftCoord U tagOf kind poolPre poolPost ix k subsetMask (countOf U tagOf pre) postC j (pre j)
    (∀ j, j ≠ ix → kind ≠ .resetAll .empty → kind ≠ .resetAll .eqPool → kind ≠ .resetAll .subsetPool →
      post j = pre j) ∧
    (∀ j t, bucketCount U tagOf (post j) t = postC j t) := by
  have hsub_src : ∀ fromPost : Bool, mono = true →
      subset (pre ix) (if fromPost then poolPost else poolPre) := by
    intro fromPost hm
    cases fromPost
    · exact hvalid ix
    · exact subset_trans (hvalid ix) (hmono hm)
  cases kind with
  | frame =>
    simp only [stepBufReducedRel] at hred
    refine ⟨fun _ _ _ _ _ => rfl, fun j t => ?_⟩
    rw [hred]; rfl
  | insertFresh fromPost =>
    have hm : mono = true := hok
    have hsub := hsub_src fromPost hm
    simp only [stepBufReducedRel, bucketCount_ite] at hred
    rcases hred with ⟨hlt, hpostIx, hother⟩
    obtain ⟨m, hff, hsrcm, hprem, htm⟩ := firstFresh_some_of_lt U tagOf hcomplete hsub k hlt
    refine ⟨fun j hj _ _ _ => by simp [liftCoord, hj], fun j t => ?_⟩
    by_cases hj : j = ix
    · subst hj
      simp only [liftCoord, ↓reduceIte] at hff ⊢
      rw [hff, bucketCount_insert_fresh U tagOf hnd (hcomplete m) hprem t, hpostIx, htm]
      unfold incBucket countOf
      by_cases ht : k = t
      · subst ht; simp
      · have ht' : t ≠ k := Ne.symm ht
        simp [ht, ht']
    · simp only [liftCoord, hj, ↓reduceIte]
      rw [hother j hj]; rfl
  | insertAny fromPost =>
    have hm : mono = true := hok
    have hsub := hsub_src fromPost hm
    simp only [stepBufReducedRel, bucketCount_ite] at hred
    rcases hred with ⟨hdisj, hother⟩
    refine ⟨fun j hj _ _ _ => by simp [liftCoord, hj], fun j t => ?_⟩
    by_cases hj : j = ix
    · subst hj
      by_cases hsame : postC j k = countOf U tagOf pre j k
      · rcases hdisj with ⟨_, hEq⟩ | ⟨_, hInc⟩
        · simp only [liftCoord, ↓reduceIte, hsame]
          rw [hEq]; rfl
        · have hk := congrFun hInc k
          simp only [incBucket, ↓reduceIte] at hk
          omega
      · rcases hdisj with ⟨_, hEq⟩ | ⟨hlt, hInc⟩
        · exact absurd (congrFun hEq k) hsame
        · obtain ⟨m, hff, hsrcm, hprem, htm⟩ := firstFresh_some_of_lt U tagOf hcomplete hsub k hlt
          simp only [liftCoord, ↓reduceIte, hsame] at hff ⊢
          rw [hff, bucketCount_insert_fresh U tagOf hnd (hcomplete m) hprem t, hInc, htm]
          unfold incBucket countOf
          by_cases ht : k = t
          · subst ht; simp
          · have ht' : t ≠ k := Ne.symm ht
            simp [ht, ht']
    · simp only [liftCoord, hj, ↓reduceIte]
      rw [hother j hj]; rfl
  | insertSubset fromPost =>
    have hm : mono = true := hok
    have hsub := hsub_src fromPost hm
    simp only [stepBufReducedRel, bucketCount_ite] at hred
    rcases hred with ⟨hbounds, hother⟩
    let src := if fromPost then poolPost else poolPre
    let allowed := fun e => diffSet src (pre ix) e && subsetMask (tagOf e)
    let delta := fun t => postC ix t - bucketCount U tagOf (pre ix) t
    have hle_allowed : ∀ t, delta t ≤ bucketCount U tagOf allowed t := by
      intro t
      have ht := hbounds t
      by_cases hmt : subsetMask t = true
      · simp only [hmt, ↓reduceIte] at ht
        have heq_cnt : bucketCount U tagOf allowed t = bucketCount U tagOf (diffSet src (pre ix)) t := by
          unfold bucketCount allowed
          congr 2; funext x
          by_cases htx : tagOf x = t
          · simp [htx, hmt]
          · simp [htx]
        rw [heq_cnt, bucketCount_diff_of_subset U tagOf hsub t]
        have h1 : countOf U tagOf pre ix t = bucketCount U tagOf (pre ix) t := rfl
        have hle_post : postC ix t ≤ bucketCount U tagOf src t := ht.2
        simp only [delta]
        omega
      · have hmtf : subsetMask t = false := Bool.eq_false_iff.mpr hmt
        simp only [hmtf, Bool.false_eq_true, ↓reduceIte] at ht
        have h1 : countOf U tagOf pre ix t = bucketCount U tagOf (pre ix) t := rfl
        have hzero : delta t = 0 := by simp only [delta]; omega
        rw [hzero]; exact Nat.zero_le _
    refine ⟨fun j hj _ _ _ => by simp [liftCoord, hj], fun j t => ?_⟩
    by_cases hj : j = ix
    · subst hj
      simp only [liftCoord, ↓reduceIte]
      have hdisj : ∀ e, pre j e = true → canonicalSubset U tagOf allowed delta e = false := by
        intro e he
        cases hcan : canonicalSubset U tagOf allowed delta e with
        | false => rfl
        | true =>
          have hall := canonicalSubset_subset U tagOf allowed delta e hcan
          simp only [allowed, Bool.and_eq_true] at hall
          have hdiff := diffSet_disjoint src (pre j) e he
          rw [hdiff] at hall
          exact Bool.noConfusion hall.1
      rw [bucketCount_union_disjoint U tagOf hdisj t]
      rw [canonicalSubset_bucketCount U tagOf hnd hcomplete allowed delta hle_allowed t]
      have ht := (hbounds t).1
      have h1 : countOf U tagOf pre j t = bucketCount U tagOf (pre j) t := rfl
      simp only [delta]
      omega
    · simp only [liftCoord, hj, ↓reduceIte]
      rw [hother j hj]; rfl
  | resetIdx mode =>
    simp only [stepBufReducedRel] at hred
    rcases hred with ⟨hmode, hother⟩
    have hle : ∀ t, postC ix t ≤ bucketCount U tagOf poolPost t := by
      cases mode with
      | empty => intro t; rw [hmode t]; exact Nat.zero_le _
      | eqPool => intro t; exact Nat.le_of_eq (hmode t)
      | subsetPool => exact hmode
    refine ⟨fun j hj _ _ _ => by simp [liftCoord, hj], fun j t => ?_⟩
    by_cases hj : j = ix
    · subst hj
      simp only [liftCoord, ↓reduceIte]
      exact canonicalSubset_bucketCount U tagOf hnd hcomplete poolPost (postC j) hle t
    · simp only [liftCoord, hj, ↓reduceIte]
      rw [hother j hj]; rfl
  | resetAll mode =>
    simp only [stepBufReducedRel] at hred
    have hle : ∀ j t, postC j t ≤ bucketCount U tagOf poolPost t := by
      cases mode with
      | empty => intro j t; rw [hred j t]; exact Nat.zero_le _
      | eqPool => intro j t; exact Nat.le_of_eq (hred j t)
      | subsetPool => exact hred
    refine ⟨fun _ _ hne1 hne2 hne3 => ?_, fun j t => ?_⟩
    · cases mode with
      | empty => exact absurd rfl hne1
      | eqPool => exact absurd rfl hne2
      | subsetPool => exact absurd rfl hne3
    · exact canonicalSubset_bucketCount U tagOf hnd hcomplete poolPost (postC j) (hle j) t
  | invalid =>
    simp [stepBufReducedRel] at hred

/-- Assemble full `stepBufConcreteRel` from the per-coordinate `liftCoord`
construction. -/
theorem stepConcreteRel_of_coords {Idx Tag Elem : Type} [DecidableEq Idx] [DecidableEq Tag] [DecidableEq Elem]
    (U : List Elem) (tagOf : Elem → Tag) (hnd : U.Nodup) (hcomplete : ∀ e : Elem, e ∈ U)
    (kind : StepBufKind) (mono : Bool) (hok : stepOk kind mono = true)
    (poolPre poolPost : Elem → Bool) (hmono : mono = true → subset poolPre poolPost)
    (ix : Idx) (k : Tag) (subsetMask : Tag → Bool)
    (pre : Idx → Elem → Bool) (hvalid : ∀ i, subset (pre i) poolPre)
    (postC : Idx → Tag → Nat)
    (hred : stepBufReducedRel kind (bucketCount U tagOf poolPre) (bucketCount U tagOf poolPost)
      ix k subsetMask (countOf U tagOf pre) postC) :
    stepBufConcreteRel tagOf kind poolPre poolPost ix k subsetMask pre
      (fun j => liftCoord U tagOf kind poolPre poolPost ix k subsetMask (countOf U tagOf pre) postC j (pre j)) := by
  have hsub_src : ∀ fromPost : Bool, mono = true →
      subset (pre ix) (if fromPost then poolPost else poolPre) := by
    intro fromPost hm
    cases fromPost
    · exact hvalid ix
    · exact subset_trans (hvalid ix) (hmono hm)
  cases kind with
  | frame => rfl
  | insertFresh fromPost =>
    have hm : mono = true := hok
    have hsub := hsub_src fromPost hm
    simp only [stepBufReducedRel, bucketCount_ite] at hred
    obtain ⟨m, hff, hsrcm, hprem, htm⟩ := firstFresh_some_of_lt U tagOf hcomplete hsub k hred.1
    refine ⟨⟨m, hsrcm, hprem, htm, ?_⟩, fun j hj => by simp [liftCoord, hj]⟩
    simp only [liftCoord, ↓reduceIte] at hff ⊢
    rw [hff]
  | insertAny fromPost =>
    have hm : mono = true := hok
    have hsub := hsub_src fromPost hm
    simp only [stepBufReducedRel, bucketCount_ite] at hred
    refine ⟨?_, fun j hj => by simp [liftCoord, hj]⟩
    by_cases hsame : postC ix k = countOf U tagOf pre ix k
    · rcases hred.1 with ⟨hpos, _⟩ | ⟨_, hInc⟩
      · obtain ⟨m, _, hprem, htm⟩ := (bucketCount_pos_iff U tagOf (pre ix) k).mpr hpos
        refine ⟨m, hsub m hprem, htm, ?_⟩
        simp only [liftCoord, ↓reduceIte, hsame]
        exact (insertElem_eq_self hprem).symm
      · have hk := congrFun hInc k
        simp only [incBucket, ↓reduceIte] at hk
        omega
    · rcases hred.1 with ⟨_, hEq⟩ | ⟨hlt, _⟩
      · exact absurd (congrFun hEq k) hsame
      · obtain ⟨m, hff, hsrcm, _, htm⟩ := firstFresh_some_of_lt U tagOf hcomplete hsub k hlt
        refine ⟨m, hsrcm, htm, ?_⟩
        simp only [liftCoord, ↓reduceIte, hsame] at hff ⊢
        rw [hff]
  | insertSubset fromPost =>
    simp only [stepBufConcreteRel]
    refine ⟨?_, ?_, fun j hj => by simp [liftCoord, hj]⟩
    · simp only [liftCoord, ↓reduceIte]
      exact subset_unionSet_left (pre ix) _
    · intro e he
      simp only [liftCoord, ↓reduceIte, unionSet, Bool.or_eq_true] at he
      rcases he with hpre | hcan
      · exact Or.inl hpre
      · have hall := canonicalSubset_subset U tagOf _ _ e hcan
        simp only [Bool.and_eq_true] at hall
        exact Or.inr ⟨diffSet_subset _ _ e hall.1, hall.2⟩
  | resetIdx mode =>
    simp only [stepBufReducedRel] at hred
    refine ⟨?_, fun j hj => by simp [liftCoord, hj]⟩
    simp only [liftCoord, ↓reduceIte]
    cases mode with
    | empty => exact canonicalSubset_zero U tagOf poolPost (postC ix) hred.1
    | eqPool => exact canonicalSubset_full U tagOf hnd hcomplete poolPost (postC ix) hred.1
    | subsetPool => exact canonicalSubset_subset U tagOf poolPost (postC ix)
  | resetAll mode =>
    simp only [stepBufReducedRel] at hred
    simp only [stepBufConcreteRel]
    cases mode with
    | empty => intro j; exact canonicalSubset_zero U tagOf poolPost (postC j) (hred j)
    | eqPool => intro j; exact canonicalSubset_full U tagOf hnd hcomplete poolPost (postC j) (hred j)
    | subsetPool => intro j; exact canonicalSubset_subset U tagOf poolPost (postC j)
  | invalid =>
    simp [stepBufReducedRel] at hred

/-- Direct derivation of backward concrete step lifting from `coord_lift_exists`
and `stepConcreteRel_of_coords`. -/
theorem step_backward_rel {Idx Tag Elem : Type} [DecidableEq Idx] [DecidableEq Tag] [DecidableEq Elem]
    (U : List Elem) (tagOf : Elem → Tag) (hnd : U.Nodup) (hcomplete : ∀ e : Elem, e ∈ U)
    (kind : StepBufKind) (mono : Bool) (hok : stepOk kind mono = true)
    (poolPre poolPost : Elem → Bool) (hmono : mono = true → subset poolPre poolPost)
    (ix : Idx) (k : Tag) (subsetMask : Tag → Bool)
    (pre : Idx → Elem → Bool) (hvalid : ∀ i, subset (pre i) poolPre)
    (postC : Idx → Tag → Nat)
    (hred : stepBufReducedRel kind (bucketCount U tagOf poolPre) (bucketCount U tagOf poolPost)
      ix k subsetMask (countOf U tagOf pre) postC) :
    ∃ post : Idx → Elem → Bool,
      stepBufConcreteRel tagOf kind poolPre poolPost ix k subsetMask pre post ∧
      countOf U tagOf post = postC := by
  let post := fun j => liftCoord U tagOf kind poolPre poolPost ix k subsetMask (countOf U tagOf pre) postC j (pre j)
  have hc := coord_lift_exists U tagOf hnd hcomplete kind mono hok poolPre poolPost hmono ix k subsetMask pre hvalid postC hred
  have hrel := stepConcreteRel_of_coords U tagOf hnd hcomplete kind mono hok poolPre poolPost hmono ix k subsetMask pre hvalid postC hred
  exact ⟨post, hrel, funext fun j => funext fun t => hc.2 j t⟩

theorem step_forward_rel {Idx Tag Elem : Type} [DecidableEq Idx] [DecidableEq Tag] [DecidableEq Elem]
    (U : List Elem) (tagOf : Elem → Tag) (hnd : U.Nodup) (hcomplete : ∀ e : Elem, e ∈ U)
    (kind : StepBufKind) (mono : Bool) (hok : stepOk kind mono = true)
    (poolPre poolPost : Elem → Bool) (hmono : mono = true → subset poolPre poolPost)
    (ix : Idx) (k : Tag) (subsetMask : Tag → Bool)
    (pre post : Idx → Elem → Bool) (hvalid : ∀ i, subset (pre i) poolPre)
    (hstep : stepBufConcreteRel tagOf kind poolPre poolPost ix k subsetMask pre post) :
    stepBufReducedRel kind (bucketCount U tagOf poolPre) (bucketCount U tagOf poolPost)
      ix k subsetMask (countOf U tagOf pre) (countOf U tagOf post) := by
  have hsub_src : ∀ fromPost : Bool, mono = true →
      subset (pre ix) (if fromPost then poolPost else poolPre) := by
    intro fromPost hm
    cases fromPost
    · exact hvalid ix
    · exact subset_trans (hvalid ix) (hmono hm)
  cases kind with
  | frame =>
    simp only [stepBufConcreteRel] at hstep
    rw [hstep]; rfl
  | insertFresh fromPost =>
    have hm : mono = true := hok
    have hsub := hsub_src fromPost hm
    simp only [stepBufConcreteRel] at hstep
    rcases hstep with ⟨⟨m, hsrcm, hprem, htm, hpostIx⟩, hother⟩
    simp only [stepBufReducedRel, bucketCount_ite]
    refine ⟨?_, ?_, fun j hj => by funext t; unfold countOf; rw [hother j hj]⟩
    · exact (exists_fresh_iff_bucketCount_lt U tagOf hcomplete hsub k).mp ⟨m, hsrcm, hprem, htm⟩
    · funext t
      unfold countOf
      rw [hpostIx, bucketCount_insert_fresh U tagOf hnd (hcomplete m) hprem t, htm]
      unfold incBucket
      by_cases ht : k = t
      · subst ht; simp
      · have ht' : t ≠ k := Ne.symm ht
        simp [ht, ht']
  | insertAny fromPost =>
    have hm : mono = true := hok
    have hsub := hsub_src fromPost hm
    simp only [stepBufConcreteRel] at hstep
    rcases hstep with ⟨⟨m, hsrcm, htm, hpostIx⟩, hother⟩
    simp only [stepBufReducedRel, bucketCount_ite]
    refine ⟨?_, fun j hj => by funext t; unfold countOf; rw [hother j hj]⟩
    cases hprem : pre ix m with
    | true =>
      left
      refine ⟨(bucketCount_pos_iff U tagOf (pre ix) k).mp ⟨m, hcomplete m, hprem, htm⟩, ?_⟩
      funext t
      unfold countOf
      rw [hpostIx, insertElem_eq_self hprem]
    | false =>
      right
      refine ⟨(exists_fresh_iff_bucketCount_lt U tagOf hcomplete hsub k).mp ⟨m, hsrcm, hprem, htm⟩, ?_⟩
      funext t
      unfold countOf
      rw [hpostIx, bucketCount_insert_fresh U tagOf hnd (hcomplete m) hprem t, htm]
      unfold incBucket
      by_cases ht : k = t
      · subst ht; simp
      · have ht' : t ≠ k := Ne.symm ht
        simp [ht, ht']
  | insertSubset fromPost =>
    have hm : mono = true := hok
    have hsub := hsub_src fromPost hm
    simp only [stepBufConcreteRel] at hstep
    rcases hstep with ⟨hpre_sub, hpost_in, hother⟩
    let src := if fromPost then poolPost else poolPre
    simp only [stepBufReducedRel, bucketCount_ite]
    refine ⟨fun t => ⟨bucketCount_mono U tagOf hpre_sub t, ?_⟩,
            fun j hj => by funext t; unfold countOf; rw [hother j hj]⟩
    by_cases hmt : subsetMask t = true
    · simp only [hmt, ↓reduceIte]
      have hpost_sub_src : subset (post ix) src := by
        intro e he
        rcases hpost_in e he with h1 | ⟨h2, _⟩
        · exact hsub e h1
        · exact h2
      exact bucketCount_mono U tagOf hpost_sub_src t
    · have hmtf : subsetMask t = false := Bool.eq_false_iff.mpr hmt
      simp only [hmtf, Bool.false_eq_true, ↓reduceIte]
      have hle1 : bucketCount U tagOf (pre ix) t ≤ bucketCount U tagOf (post ix) t :=
        bucketCount_mono U tagOf hpre_sub t
      have hle2 : bucketCount U tagOf (post ix) t ≤ bucketCount U tagOf (pre ix) t := by
        unfold bucketCount
        have hfl : U.filter (fun x => post ix x && decide (tagOf x = t)) =
            U.filter (fun x => pre ix x && decide (tagOf x = t)) := by
          congr 1; funext x
          by_cases htx : tagOf x = t
          · cases hpx : post ix x with
            | false =>
              cases hprex : pre ix x with
              | false => simp
              | true =>
                have := hpre_sub x hprex
                rw [hpx] at this
                exact Bool.noConfusion this
            | true =>
              rcases hpost_in x hpx with hprex | ⟨_, hmask⟩
              · simp [hprex, htx]
              · rw [htx, hmtf] at hmask
                exact Bool.noConfusion hmask
          · simp [htx]
        rw [hfl]
        exact Nat.le_refl _
      exact Nat.le_antisymm hle2 hle1
  | resetIdx mode =>
    simp only [stepBufConcreteRel] at hstep
    rcases hstep with ⟨hmode, hother⟩
    refine ⟨?_, fun j hj => by funext t; unfold countOf; rw [hother j hj]⟩
    cases mode with
    | empty => intro t; unfold countOf; rw [hmode, bucketCount_empty]
    | eqPool => intro t; unfold countOf; rw [hmode]
    | subsetPool => intro t; exact bucketCount_mono U tagOf hmode t
  | resetAll mode =>
    simp only [stepBufConcreteRel] at hstep
    cases mode with
    | empty => intro j t; unfold countOf; rw [hstep j, bucketCount_empty]
    | eqPool => intro j t; unfold countOf; rw [hstep j]
    | subsetPool => intro j t; exact bucketCount_mono U tagOf (hstep j) t
  | invalid =>
    simp [stepBufConcreteRel] at hstep

theorem step_preserves_valid {Idx Tag Elem : Type} [DecidableEq Idx] [DecidableEq Tag] [DecidableEq Elem]
    (tagOf : Elem → Tag) (kind : StepBufKind) (mono : Bool) (hok : stepOk kind mono = true)
    (poolPre poolPost : Elem → Bool) (hmono : mono = true → subset poolPre poolPost)
    (ix : Idx) (k : Tag) (subsetMask : Tag → Bool)
    (pre post : Idx → Elem → Bool) (hvalid : ∀ i, subset (pre i) poolPre)
    (hstep : stepBufConcreteRel tagOf kind poolPre poolPost ix k subsetMask pre post) :
    ∀ i, subset (post i) poolPost := by
  have hkeep : mono = true → ∀ i, subset (pre i) poolPost :=
    fun hm i => subset_trans (hvalid i) (hmono hm)
  cases kind with
  | frame =>
    have hm : mono = true := hok
    rw [hstep]
    exact hkeep hm
  | insertFresh fromPost =>
    have hm : mono = true := hok
    rcases hstep with ⟨⟨m, hsrcm, _, _, hpostIx⟩, hother⟩
    have hm_post : poolPost m = true := by
      cases fromPost
      · exact hmono hm m hsrcm
      · exact hsrcm
    intro i
    by_cases hi : i = ix
    · subst hi; rw [hpostIx]; exact insertElem_subset hm_post (hkeep hm i)
    · rw [hother i hi]; exact hkeep hm i
  | insertAny fromPost =>
    have hm : mono = true := hok
    rcases hstep with ⟨⟨m, hsrcm, _, hpostIx⟩, hother⟩
    have hm_post : poolPost m = true := by
      cases fromPost
      · exact hmono hm m hsrcm
      · exact hsrcm
    intro i
    by_cases hi : i = ix
    · subst hi; rw [hpostIx]; exact insertElem_subset hm_post (hkeep hm i)
    · rw [hother i hi]; exact hkeep hm i
  | insertSubset fromPost =>
    have hm : mono = true := hok
    rcases hstep with ⟨_, hpost_in, hother⟩
    intro i
    by_cases hi : i = ix
    · subst hi
      intro e he
      rcases hpost_in e he with h1 | ⟨h2, _⟩
      · exact hkeep hm i e h1
      · cases fromPost
        · exact hmono hm e h2
        · exact h2
    · rw [hother i hi]; exact hkeep hm i
  | resetIdx mode =>
    have hm : mono = true := hok
    rcases hstep with ⟨hmode, hother⟩
    intro i
    by_cases hi : i = ix
    · subst hi
      cases mode with
      | empty => rw [hmode]; exact emptySet_subset poolPost
      | eqPool => rw [hmode]; exact subset_refl poolPost
      | subsetPool => exact hmode
    · rw [hother i hi]; exact hkeep hm i
  | resetAll mode =>
    intro i
    cases mode with
    | empty => rw [hstep i]; exact emptySet_subset poolPost
    | eqPool => rw [hstep i]; exact subset_refl poolPost
    | subsetPool => exact hstep i
  | invalid => exact False.elim hstep

theorem buf_coord_eq_iff_counts_eq_of_step
    {Idx Tag Elem : Type} [DecidableEq Idx] [DecidableEq Tag] [DecidableEq Elem]
    (U : List Elem) (tagOf : Elem → Tag) (hcomplete : ∀ e : Elem, e ∈ U)
    (kind : StepBufKind) (mono : Bool) (hpres : stepBufPreservesBufEq kind mono = true)
    (poolPre poolPost : Elem → Bool) (hmono : mono = true → subset poolPre poolPost)
    (ix : Idx) (k : Tag) (subsetMask : Tag → Bool)
    (pre post : Idx → Elem → Bool) (hvalid : ∀ i, subset (pre i) poolPre)
    (hstep : stepBufConcreteRel tagOf kind poolPre poolPost ix k subsetMask pre post)
    (i : Idx) :
    post i = pre i ↔ countOf U tagOf post i = countOf U tagOf pre i := by
  constructor
  · intro h; funext t; unfold countOf; rw [h]
  · intro hcnt
    have hcnt' : ∀ t, bucketCount U tagOf (post i) t = bucketCount U tagOf (pre i) t :=
      fun t => congrFun hcnt t
    cases kind with
    | frame => rw [hstep]
    | insertFresh fromPost =>
      rcases hstep with ⟨⟨m, _, _, _, hpostIx⟩, hother⟩
      by_cases hi : i = ix
      · subst hi
        have hsub : subset (pre i) (post i) := hpostIx.symm ▸ subset_insertElem m (pre i)
        exact (eq_of_subset_of_bucketCount_eq U tagOf hcomplete hsub fun t => (hcnt' t).symm).symm
      · exact hother i hi
    | insertAny fromPost =>
      rcases hstep with ⟨⟨m, _, _, hpostIx⟩, hother⟩
      by_cases hi : i = ix
      · subst hi
        have hsub : subset (pre i) (post i) := hpostIx.symm ▸ subset_insertElem m (pre i)
        exact (eq_of_subset_of_bucketCount_eq U tagOf hcomplete hsub fun t => (hcnt' t).symm).symm
      · exact hother i hi
    | insertSubset fromPost =>
      rcases hstep with ⟨hsub, _, hother⟩
      by_cases hi : i = ix
      · subst hi
        exact (eq_of_subset_of_bucketCount_eq U tagOf hcomplete hsub fun t => (hcnt' t).symm).symm
      · exact hother i hi
    | resetIdx mode =>
      rcases hstep with ⟨hmode, hother⟩
      by_cases hi : i = ix
      · subst hi
        cases mode with
        | empty =>
          have hsub : subset (post i) (pre i) := hmode.symm ▸ emptySet_subset (pre i)
          exact eq_of_subset_of_bucketCount_eq U tagOf hcomplete hsub hcnt'
        | eqPool =>
          have hm : mono = true := hpres
          have hsub : subset (pre i) (post i) := hmode.symm ▸ subset_trans (hvalid i) (hmono hm)
          exact (eq_of_subset_of_bucketCount_eq U tagOf hcomplete hsub fun t => (hcnt' t).symm).symm
        | subsetPool => exact Bool.noConfusion hpres
      · exact hother i hi
    | resetAll mode =>
      cases mode with
      | empty =>
        have hsub : subset (post i) (pre i) := (hstep i).symm ▸ emptySet_subset (pre i)
        exact eq_of_subset_of_bucketCount_eq U tagOf hcomplete hsub hcnt'
      | eqPool =>
        have hm : mono = true := hpres
        have hsub : subset (pre i) (post i) := (hstep i).symm ▸ subset_trans (hvalid i) (hmono hm)
        exact (eq_of_subset_of_bucketCount_eq U tagOf hcomplete hsub fun t => (hcnt' t).symm).symm
      | subsetPool => exact Bool.noConfusion hpres
    | invalid => exact False.elim hstep

def bufSubChangedConcrete {Idx Elem : Type} (kind : BufSubKind Idx) (pre post : Idx → Elem → Bool) : Prop :=
  match kind with
  | .none => False
  | .whole => post ≠ pre
  | .indices ixs => ∃ i, i ∈ ixs ∧ post i ≠ pre i

def bufSubChangedReduced {Idx Tag : Type} (kind : BufSubKind Idx) (preC postC : Idx → Tag → Nat) : Prop :=
  match kind with
  | .none => False
  | .whole => postC ≠ preC
  | .indices ixs => ∃ i, i ∈ ixs ∧ postC i ≠ preC i

/-- Parametric Konnov–Widder message-counting model covering safety, constrained
safety, and `WF`/`SF` fair temporal liveness over one subset buffer `Idx → Elem → Bool`. -/
structure Model (Core Idx Tag Elem W : Type) [DecidableEq Idx] [DecidableEq Tag] [DecidableEq Elem]
    (InitCount StepCount : Nat) where
  univ : List Elem
  univ_nodup : univ.Nodup
  univ_complete : ∀ e : Elem, e ∈ univ
  tagOf : Elem → Tag
  pool : Core → Elem → Bool
  initBuf : Fin InitCount → InitBufKind
  initGuard : Fin InitCount → Core → W → Prop
  stepBuf : Fin StepCount → StepBufKind
  poolMono : Fin StepCount → Bool
  stepValid : ∀ sb : Fin StepCount, stepOk (stepBuf sb) (poolMono sb) = true
  stepGuard : Fin StepCount → Core → Core → (Idx → Tag → Nat) → (Idx → Tag → Nat) → W → Prop
  stepIdx : Fin StepCount → Core → W → Idx
  stepTag : Fin StepCount → Core → W → Tag
  stepSubsetMask : Fin StepCount → Core → W → Tag → Bool := fun _ _ _ _ => true
  observe : Core → (Idx → Tag → Nat) → Prop
  initObserve : Core → (Idx → Tag → Nat) → Prop := fun _ _ => True
  constraint : Core → (Idx → Tag → Nat) → Prop := fun _ _ => True
  actionConstraint : Core → Core → (Idx → Tag → Nat) → (Idx → Tag → Nat) → Prop := fun _ _ _ _ => True
  actionObserve : Core → Core → (Idx → Tag → Nat) → (Idx → Tag → Nat) → Prop := fun _ _ _ _ => True
  stateAtomCount : Nat := 0
  actionAtomCount : Nat := 0
  fairCount : Nat := 0
  stateAtom : Fin stateAtomCount → Core → (Idx → Tag → Nat) → Prop := fun _ _ _ => True
  actionAtomAction : Fin actionAtomCount → Core → Core → (Idx → Tag → Nat) → (Idx → Tag → Nat) → Prop := fun _ _ _ _ _ => True
  actionAtomCoreSub : Fin actionAtomCount → Core → Core → (Idx → Tag → Nat) → (Idx → Tag → Nat) → Prop := fun _ _ _ _ _ => True
  actionAtomSubBuf : Fin actionAtomCount → BufSubKind Idx := fun _ => .none
  actionAtomBufEqOk : ∀ (j : Fin actionAtomCount) (sb : Fin StepCount),
    (actionAtomSubBuf j).isActive = true → stepBufPreservesBufEq (stepBuf sb) (poolMono sb) = true := by
    intro _ _ h; cases h
  fairStrong : Fin fairCount → Bool := fun _ => false
  fairEnabledIsGraph : Fin fairCount → Bool := fun _ => true
  fairAction : Fin fairCount → Core → Core → (Idx → Tag → Nat) → (Idx → Tag → Nat) → Prop := fun _ _ _ _ _ => True
  fairCoreSub : Fin fairCount → Core → Core → (Idx → Tag → Nat) → (Idx → Tag → Nat) → Prop := fun _ _ _ _ _ => True
  fairSubBuf : Fin fairCount → BufSubKind Idx := fun _ => .none
  fairRawEnabled : Fin fairCount → Core → (Idx → Tag → Nat) → Prop := fun _ _ _ => True
  fairBufEqOk : ∀ (k : Fin fairCount) (sb : Fin StepCount),
    (fairSubBuf k).isActive = true → stepBufPreservesBufEq (stepBuf sb) (poolMono sb) = true := by
    intro _ _ h; cases h

namespace Model
variable {Core Idx Tag Elem W : Type} [DecidableEq Idx] [DecidableEq Tag] [DecidableEq Elem]
variable {InitCount StepCount : Nat}
variable (m : Model Core Idx Tag Elem W InitCount StepCount)

abbrev Buf (_m : Model Core Idx Tag Elem W InitCount StepCount) := Idx → Elem → Bool
abbrev CountMap (_m : Model Core Idx Tag Elem W InitCount StepCount) := Idx → Tag → Nat
abbrev CState (_m : Model Core Idx Tag Elem W InitCount StepCount) := Core × (Idx → Elem → Bool)
abbrev RState (_m : Model Core Idx Tag Elem W InitCount StepCount) := Core × (Idx → Tag → Nat)

def project (s : m.CState) : m.RState :=
  (s.1, countOf m.univ m.tagOf s.2)

def valid (s : m.CState) : Prop :=
  ∀ i : Idx, subset (s.2 i) (m.pool s.1)

def poolCounts (c : Core) : Tag → Nat :=
  bucketCount m.univ m.tagOf (m.pool c)

def concrete : System m.CState where
  initial s :=
    ∃ (ib : Fin InitCount) (w : W),
      m.initGuard ib s.1 w ∧
      initBufConcreteRel (m.initBuf ib) (m.pool s.1) s.2
  next s t :=
    ∃ (sb : Fin StepCount) (w : W),
      m.stepGuard sb s.1 t.1 (countOf m.univ m.tagOf s.2) (countOf m.univ m.tagOf t.2) w ∧
      (m.poolMono sb = true → subset (m.pool s.1) (m.pool t.1)) ∧
      stepBufConcreteRel m.tagOf (m.stepBuf sb) (m.pool s.1) (m.pool t.1)
        (m.stepIdx sb s.1 w) (m.stepTag sb s.1 w) (m.stepSubsetMask sb s.1 w) s.2 t.2
  safe s := m.observe s.1 (countOf m.univ m.tagOf s.2)

def reduced : System m.RState where
  initial a :=
    ∃ (ib : Fin InitCount) (w : W),
      m.initGuard ib a.1 w ∧
      initBufReducedRel (m.initBuf ib) (m.poolCounts a.1) a.2
  next a b :=
    ∃ (sb : Fin StepCount) (w : W),
      m.stepGuard sb a.1 b.1 a.2 b.2 w ∧
      (m.poolMono sb = true → subset (m.pool a.1) (m.pool b.1)) ∧
      stepBufReducedRel (m.stepBuf sb) (m.poolCounts a.1) (m.poolCounts b.1)
        (m.stepIdx sb a.1 w) (m.stepTag sb a.1 w) (m.stepSubsetMask sb a.1 w) a.2 b.2
  safe a := m.observe a.1 a.2

theorem initial_valid (s : m.CState) (hi : m.concrete.initial s) : m.valid s := by
  obtain ⟨ib, _, _, hbuf⟩ := hi
  cases hkind : m.initBuf ib with
  | empty =>
    rw [hkind] at hbuf
    intro i; rw [hbuf i]; exact emptySet_subset _
  | eqPool =>
    rw [hkind] at hbuf
    intro i; rw [hbuf i]; exact subset_refl _
  | subsetPool =>
    rw [hkind] at hbuf
    exact hbuf

theorem step_valid (s t : m.CState) (hv : m.valid s) (hn : m.concrete.next s t) : m.valid t := by
  obtain ⟨sb, w, _, hmono, hbuf⟩ := hn
  exact step_preserves_valid m.tagOf (m.stepBuf sb) (m.poolMono sb) (m.stepValid sb)
    (m.pool s.1) (m.pool t.1) hmono (m.stepIdx sb s.1 w) (m.stepTag sb s.1 w)
    (m.stepSubsetMask sb s.1 w) s.2 t.2 hv hbuf

theorem initial_iff (a : m.RState) :
    m.reduced.initial a ↔ ∃ s, m.concrete.initial s ∧ m.project s = a := by
  constructor
  · rintro ⟨ib, w, hg, hred⟩
    cases hkind : m.initBuf ib with
    | empty =>
      rw [hkind] at hred
      refine ⟨(a.1, fun _ => emptySet), ⟨ib, w, hg, ?_⟩, ?_⟩
      · rw [hkind]; intro _; rfl
      · exact Prod.ext rfl (funext fun i => funext fun t => by
          dsimp only [project, countOf]; rw [bucketCount_empty, hred i t])
    | eqPool =>
      rw [hkind] at hred
      refine ⟨(a.1, fun _ => m.pool a.1), ⟨ib, w, hg, ?_⟩, ?_⟩
      · rw [hkind]; intro _; rfl
      · exact Prod.ext rfl (funext fun i => funext fun t => (hred i t).symm)
    | subsetPool =>
      rw [hkind] at hred
      let buf := fun i => canonicalSubset m.univ m.tagOf (m.pool a.1) (a.2 i)
      refine ⟨(a.1, buf), ⟨ib, w, hg, ?_⟩, ?_⟩
      · rw [hkind]; intro i; exact canonicalSubset_subset m.univ m.tagOf (m.pool a.1) (a.2 i)
      · exact Prod.ext rfl (funext fun i => funext fun t =>
          canonicalSubset_bucketCount m.univ m.tagOf m.univ_nodup m.univ_complete (m.pool a.1) (a.2 i) (hred i) t)
  · rintro ⟨s, ⟨ib, w, hg, hbuf⟩, rfl⟩
    refine ⟨ib, w, hg, ?_⟩
    cases hkind : m.initBuf ib with
    | empty =>
      rw [hkind] at hbuf
      intro i t; dsimp only [project, countOf]; rw [hbuf i, bucketCount_empty]
    | eqPool =>
      rw [hkind] at hbuf
      intro i t; dsimp only [project, countOf]; rw [hbuf i]; rfl
    | subsetPool =>
      rw [hkind] at hbuf
      intro i t; exact bucketCount_mono m.univ m.tagOf (hbuf i) t

theorem forward_step (s t : m.CState) (hv : m.valid s) (hn : m.concrete.next s t) :
    m.reduced.next (m.project s) (m.project t) := by
  obtain ⟨sb, w, hg, hmono, hbuf⟩ := hn
  exact ⟨sb, w, hg, hmono,
    step_forward_rel m.univ m.tagOf m.univ_nodup m.univ_complete
      (m.stepBuf sb) (m.poolMono sb) (m.stepValid sb)
      (m.pool s.1) (m.pool t.1) hmono (m.stepIdx sb s.1 w) (m.stepTag sb s.1 w)
      (m.stepSubsetMask sb s.1 w) s.2 t.2 hv hbuf⟩

theorem backward_step (s : m.CState) (a : m.RState) (hv : m.valid s) (hn : m.reduced.next (m.project s) a) :
    ∃ t : m.CState, m.concrete.next s t ∧ m.project t = a := by
  obtain ⟨sb, w, hg, hmono, hbuf⟩ := hn
  obtain ⟨post, hpost_rel, hpost_cnt⟩ :=
    step_backward_rel m.univ m.tagOf m.univ_nodup m.univ_complete
      (m.stepBuf sb) (m.poolMono sb) (m.stepValid sb)
      (m.pool s.1) (m.pool a.1) hmono (m.stepIdx sb s.1 w) (m.stepTag sb s.1 w)
      (m.stepSubsetMask sb s.1 w) s.2 hv a.2 hbuf
  refine ⟨(a.1, post), ⟨sb, w, ?_, hmono, hpost_rel⟩, Prod.ext rfl hpost_cnt⟩
  rw [hpost_cnt]
  exact hg

def application : PipelineRule.Application m.concrete m.reduced m.project where
  valid := m.valid
  initialValid := m.initial_valid
  closed := m.step_valid
  initial := m.initial_iff
  forward := m.forward_step
  backward := m.backward_step
  observe := fun _ _ => Iff.rfl

def reachProject (s : {x // Reachable m.concrete x}) : {y // Reachable m.reduced y} :=
  m.application.project s

theorem certificate :
    Certificate (reachableSystem m.concrete) (reachableSystem m.reduced) m.reachProject :=
  m.application.certificate

theorem optimization_correct :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ a, Reachable m.reduced a → m.reduced.safe a) :=
  m.application.optimization_correct

theorem specification_correct :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ a, Reachable (withStuttering m.reduced) a → m.reduced.safe a) :=
  m.application.specification_correct

theorem counterexample_lifts {a} (ha : Reachable m.reduced a) (bad : ¬ m.reduced.safe a) :
    ∃ s, Reachable m.concrete s ∧ m.project s = a ∧ ¬ m.concrete.safe s :=
  m.application.counterexample_lifts ha bad

theorem deadlock_preserved (s : {x // Reachable m.concrete x}) :
    (¬ ∃ t, m.concrete.next s.val t) ↔ (¬ ∃ a, m.reduced.next (m.project s.val) a) :=
  m.application.deadlock_preserved s

/-! ### Constrained Safety -/

def constrainedConcrete : ConstrainedSystem m.CState where
  toSystem := m.concrete
  initSafe s := m.initObserve s.1 (countOf m.univ m.tagOf s.2)
  constraint s := m.constraint s.1 (countOf m.univ m.tagOf s.2)
  actionConstraint s t :=
    m.actionConstraint s.1 t.1 (countOf m.univ m.tagOf s.2) (countOf m.univ m.tagOf t.2)
  actionSafe s t :=
    m.actionObserve s.1 t.1 (countOf m.univ m.tagOf s.2) (countOf m.univ m.tagOf t.2)

def constrainedReduced : ConstrainedSystem m.RState where
  toSystem := m.reduced
  initSafe a := m.initObserve a.1 a.2
  constraint a := m.constraint a.1 a.2
  actionConstraint a b := m.actionConstraint a.1 b.1 a.2 b.2
  actionSafe a b := m.actionObserve a.1 b.1 a.2 b.2

theorem constrained_certificate :
    ConstrainedCertificate
      (reachableConstrainedSystem m.constrainedConcrete)
      (reachableConstrainedSystem m.constrainedReduced)
      m.reachProject :=
  constrainedOfProjectedAction m.certificate
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)

theorem constrained_optimization_correct :
    ConstrainedSafe m.constrainedConcrete ↔ ConstrainedSafe m.constrainedReduced :=
  reachableConstrained_optimization_correct m.constrained_certificate

theorem constrained_init_counterexample_lifts {a}
    (ha : m.constrainedReduced.initial a)
    (bad : ¬ (m.constrainedReduced.safe a ∧ m.constrainedReduced.initSafe a)) :
    ∃ s, m.constrainedConcrete.initial s ∧ m.project s = a ∧
      ¬ (m.constrainedConcrete.safe s ∧ m.constrainedConcrete.initSafe s) :=
  reachableConstrained_init_counterexample_lifts m.constrained_certificate (fun _ => rfl) ha bad

theorem constrained_step_counterexample_lifts {a b}
    (ha : AdmittedReachable m.constrainedReduced a) (hab : m.constrainedReduced.next a b)
    (bad : ¬ (m.constrainedReduced.safe b ∧ m.constrainedReduced.actionSafe a b)) :
    ∃ s t, AdmittedReachable m.constrainedConcrete s ∧ m.constrainedConcrete.next s t ∧
      m.project s = a ∧ m.project t = b ∧
      ¬ (m.constrainedConcrete.safe t ∧ m.constrainedConcrete.actionSafe s t) :=
  reachableConstrained_step_counterexample_lifts m.constrained_certificate (fun _ => rfl) ha hab bad

theorem admitted_deadlock_preserved :
    (∃ s, AdmittedReachable m.constrainedConcrete s ∧ ¬ ∃ t, m.constrainedConcrete.next s t) ↔
    (∃ a, AdmittedReachable m.constrainedReduced a ∧ ¬ ∃ b, m.constrainedReduced.next a b) :=
  reachableConstrained_admitted_deadlock_preserved m.constrained_certificate

/-! ### Fair Temporal Liveness & 2-Round Periodic Concrete Lasso Lifting -/

private theorem bufSubChanged_iff_of_step {s t : m.CState} (hv : m.valid s)
    (hst : m.concrete.next s t ∨ s = t) (kind : BufSubKind Idx)
    (hok : kind.isActive = true → ∀ sb : Fin StepCount, stepBufPreservesBufEq (m.stepBuf sb) (m.poolMono sb) = true) :
    bufSubChangedConcrete kind s.2 t.2 ↔
      bufSubChangedReduced kind (countOf m.univ m.tagOf s.2) (countOf m.univ m.tagOf t.2) := by
  cases kind with
  | none => exact Iff.rfl
  | whole =>
    have hpres : ∀ sb, stepBufPreservesBufEq (m.stepBuf sb) (m.poolMono sb) = true := hok rfl
    have heq_iff : t.2 = s.2 ↔ countOf m.univ m.tagOf t.2 = countOf m.univ m.tagOf s.2 := by
      rcases hst with ⟨sb, w, _, hmono, hbuf⟩ | rfl
      · constructor
        · intro h; rw [h]
        · intro hcnt
          funext i
          exact (buf_coord_eq_iff_counts_eq_of_step m.univ m.tagOf m.univ_complete
            (m.stepBuf sb) (m.poolMono sb) (hpres sb) (m.pool s.1) (m.pool t.1) hmono
            (m.stepIdx sb s.1 w) (m.stepTag sb s.1 w) (m.stepSubsetMask sb s.1 w)
            s.2 t.2 hv hbuf i).mpr (congrFun hcnt i)
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
    exact not_congr heq_iff
  | indices ixs =>
    cases ixs with
    | nil =>
      constructor
      · rintro ⟨_, h, _⟩; cases h
      · rintro ⟨_, h, _⟩; cases h
    | cons x xs =>
      have hpres : ∀ sb, stepBufPreservesBufEq (m.stepBuf sb) (m.poolMono sb) = true := hok rfl
      have hcoord : ∀ i, t.2 i = s.2 i ↔ countOf m.univ m.tagOf t.2 i = countOf m.univ m.tagOf s.2 i := by
        intro i
        rcases hst with ⟨sb, w, _, hmono, hbuf⟩ | rfl
        · exact buf_coord_eq_iff_counts_eq_of_step m.univ m.tagOf m.univ_complete
            (m.stepBuf sb) (m.poolMono sb) (hpres sb) (m.pool s.1) (m.pool t.1) hmono
            (m.stepIdx sb s.1 w) (m.stepTag sb s.1 w) (m.stepSubsetMask sb s.1 w)
            s.2 t.2 hv hbuf i
        · exact ⟨fun _ => rfl, fun _ => rfl⟩
      constructor
      · rintro ⟨i, hi, hne⟩; exact ⟨i, hi, fun h => hne ((hcoord i).mpr h)⟩
      · rintro ⟨i, hi, hne⟩; exact ⟨i, hi, fun h => hne ((hcoord i).mp h)⟩

def concreteActionAtom (j : Fin m.actionAtomCount) (s t : m.CState) : Prop :=
  if (m.actionAtomSubBuf j).isActive then
    m.actionAtomAction j s.1 t.1 (countOf m.univ m.tagOf s.2) (countOf m.univ m.tagOf t.2) ∧
      (m.actionAtomCoreSub j s.1 t.1 (countOf m.univ m.tagOf s.2) (countOf m.univ m.tagOf t.2) ∨
       bufSubChangedConcrete (m.actionAtomSubBuf j) s.2 t.2)
  else
    m.actionAtomAction j s.1 t.1 (countOf m.univ m.tagOf s.2) (countOf m.univ m.tagOf t.2)

def reducedActionAtom (j : Fin m.actionAtomCount) (a b : m.RState) : Prop :=
  if (m.actionAtomSubBuf j).isActive then
    m.actionAtomAction j a.1 b.1 a.2 b.2 ∧
      (m.actionAtomCoreSub j a.1 b.1 a.2 b.2 ∨ bufSubChangedReduced (m.actionAtomSubBuf j) a.2 b.2)
  else
    m.actionAtomAction j a.1 b.1 a.2 b.2

def concreteFairTaken (k : Fin m.fairCount) (s t : m.CState) : Prop :=
  if (m.fairSubBuf k).isActive then
    m.fairAction k s.1 t.1 (countOf m.univ m.tagOf s.2) (countOf m.univ m.tagOf t.2) ∧
      (m.fairCoreSub k s.1 t.1 (countOf m.univ m.tagOf s.2) (countOf m.univ m.tagOf t.2) ∨
       bufSubChangedConcrete (m.fairSubBuf k) s.2 t.2)
  else
    m.fairAction k s.1 t.1 (countOf m.univ m.tagOf s.2) (countOf m.univ m.tagOf t.2)

def reducedFairTaken (k : Fin m.fairCount) (a b : m.RState) : Prop :=
  if (m.fairSubBuf k).isActive then
    m.fairAction k a.1 b.1 a.2 b.2 ∧
      (m.fairCoreSub k a.1 b.1 a.2 b.2 ∨ bufSubChangedReduced (m.fairSubBuf k) a.2 b.2)
  else
    m.fairAction k a.1 b.1 a.2 b.2

def toTemporalProjection :
    TemporalProjection m.CState m.RState m.stateAtomCount m.actionAtomCount m.fairCount where
  concrete := m.constrainedConcrete
  reduced := m.constrainedReduced
  project := m.project
  valid := m.valid
  initialValid := m.initial_valid
  closed := m.step_valid
  initial := m.initial_iff
  forward := m.forward_step
  backward := m.backward_step
  constraint_iff := fun _ _ => Iff.rfl
  actionConstraint_iff := fun _ _ _ _ => Iff.rfl
  concreteStateAtom := fun i s => m.stateAtom i s.1 (countOf m.univ m.tagOf s.2)
  reducedStateAtom := fun i a => m.stateAtom i a.1 a.2
  stateAtom_iff := fun _ _ _ => Iff.rfl
  concreteActionAtom := m.concreteActionAtom
  reducedActionAtom := m.reducedActionAtom
  actionAtom_iff := fun j s t hv hst => by
    unfold concreteActionAtom reducedActionAtom
    cases hact : (m.actionAtomSubBuf j).isActive with
    | false => simp [project]
    | true =>
      simp only [↓reduceIte, project]
      exact and_congr Iff.rfl (or_congr Iff.rfl
        (m.bufSubChanged_iff_of_step hv hst (m.actionAtomSubBuf j) (fun h sb => m.actionAtomBufEqOk j sb h)))
  fairStrong := m.fairStrong
  fairEnabledIsGraph := m.fairEnabledIsGraph
  concreteFairTaken := m.concreteFairTaken
  reducedFairTaken := m.reducedFairTaken
  concreteFairRawEnabled := fun k s => m.fairRawEnabled k s.1 (countOf m.univ m.tagOf s.2)
  reducedFairRawEnabled := fun k a => m.fairRawEnabled k a.1 a.2
  fairTaken_iff_of_step := fun k s t hv hst => by
    unfold concreteFairTaken reducedFairTaken
    cases hact : (m.fairSubBuf k).isActive with
    | false => simp [project]
    | true =>
      simp only [↓reduceIte, project]
      exact and_congr Iff.rfl (or_congr Iff.rfl
        (m.bufSubChanged_iff_of_step hv hst (m.fairSubBuf k) (fun h sb => m.fairBufEqOk k sb h)))
  fairRawEnabled_iff := fun _ _ _ => Iff.rfl

abbrev ConcreteFairTrace (σ : Nat → m.CState) : Prop :=
  m.toTemporalProjection.ConcreteFairTrace σ

abbrev ReducedFairTrace (τ : Nat → m.RState) : Prop :=
  m.toTemporalProjection.ReducedFairTrace τ

abbrev evalConcreteLtl (φ : LtlFormula m.stateAtomCount m.actionAtomCount)
    (σ : Nat → m.CState) (n : Nat) : Prop :=
  m.toTemporalProjection.evalConcreteLtl φ σ n

abbrev evalReducedLtl (φ : LtlFormula m.stateAtomCount m.actionAtomCount)
    (τ : Nat → m.RState) (n : Nat) : Prop :=
  m.toTemporalProjection.evalReducedLtl φ τ n

theorem trace_projects (σ : Nat → m.CState) (hσ : m.ConcreteFairTrace σ) :
    let τ : Nat → m.RState := fun n => m.project (σ n)
    m.ReducedFairTrace τ ∧
      ∀ φ n, m.evalConcreteLtl φ σ n ↔ m.evalReducedLtl φ τ n :=
  m.toTemporalProjection.trace_projects σ hσ

theorem reduced_trace_lifts (τ : Nat → m.RState) (hτ : m.ReducedFairTrace τ) :
    ∃ σ : Nat → m.CState,
      m.ConcreteFairTrace σ ∧
      (∀ n, m.project (σ n) = τ n) ∧
      (∀ φ n, m.evalConcreteLtl φ σ n ↔ m.evalReducedLtl φ τ n) :=
  m.toTemporalProjection.reduced_trace_lifts τ hτ

theorem temporal_optimization_correct (φ : LtlFormula m.stateAtomCount m.actionAtomCount) :
    (∀ σ, m.ConcreteFairTrace σ → m.evalConcreteLtl φ σ 0) ↔
    (∀ τ, m.ReducedFairTrace τ → m.evalReducedLtl φ τ 0) :=
  m.toTemporalProjection.temporal_optimization_correct φ

abbrev ReducedLasso (_m : Model Core Idx Tag Elem W InitCount StepCount) :=
  TemporalProjectionRule.ReducedLasso (Core × (Idx → Tag → Nat))

private def liftBufStep (a b : m.RState) (buf : Idx → Elem → Bool) : Idx → Elem → Bool :=
  @dite _ (m.toTemporalProjection.admittedStepReduced a b) (Classical.propDecidable _)
    (fun hstep =>
      let sb := Classical.choose hstep.1
      let w := Classical.choose (Classical.choose_spec hstep.1)
      fun j => liftCoord m.univ m.tagOf (m.stepBuf sb) (m.pool a.1) (m.pool b.1)
        (m.stepIdx sb a.1 w) (m.stepTag sb a.1 w) (m.stepSubsetMask sb a.1 w) a.2 b.2 j (buf j))
    (fun _ => buf)

private theorem liftBufStep_coord_isMonoOrConst (a b : m.RState) (j : Idx) :
    ∃ f : (Elem → Bool) → (Elem → Bool),
      IsMonoOrConst f ∧ ∀ buf, m.liftBufStep a b buf j = f (buf j) := by
  unfold liftBufStep
  by_cases hstep : m.toTemporalProjection.admittedStepReduced a b
  · simp only [hstep, ↓reduceDIte]
    let sb := Classical.choose hstep.1
    let w := Classical.choose (Classical.choose_spec hstep.1)
    exact ⟨_, liftCoord_isMonoOrConst m.univ m.tagOf (m.stepBuf sb) (m.pool a.1) (m.pool b.1)
      (m.stepIdx sb a.1 w) (m.stepTag sb a.1 w) (m.stepSubsetMask sb a.1 w) a.2 b.2 j, fun _ => rfl⟩
  · simp only [hstep, ↓reduceDIte]
    exact ⟨fun r => r, isMonoOrConst_id, fun _ => rfl⟩

private theorem liftBufStep_sound (a b : m.RState)
    (hab : m.toTemporalProjection.admittedOrStutterReduced a b)
    (buf : Idx → Elem → Bool) (hv : m.valid (a.1, buf)) (hcnt : countOf m.univ m.tagOf buf = a.2) :
    m.toTemporalProjection.admittedOrStutterConcrete (a.1, buf) (b.1, m.liftBufStep a b buf) ∧
    m.valid (b.1, m.liftBufStep a b buf) ∧
    countOf m.univ m.tagOf (m.liftBufStep a b buf) = b.2 := by
  unfold liftBufStep
  by_cases hstep : m.toTemporalProjection.admittedStepReduced a b
  · simp only [hstep, ↓reduceDIte]
    let sb := Classical.choose hstep.1
    let hexW := Classical.choose_spec hstep.1
    let w := Classical.choose hexW
    have hspec := Classical.choose_spec hexW
    have hred : stepBufReducedRel (m.stepBuf sb) (m.poolCounts a.1) (m.poolCounts b.1)
        (m.stepIdx sb a.1 w) (m.stepTag sb a.1 w) (m.stepSubsetMask sb a.1 w)
        (countOf m.univ m.tagOf buf) b.2 := by
      rw [hcnt]; exact hspec.2.2
    have hcoords := coord_lift_exists m.univ m.tagOf m.univ_nodup m.univ_complete
      (m.stepBuf sb) (m.poolMono sb) (m.stepValid sb) (m.pool a.1) (m.pool b.1) hspec.2.1
      (m.stepIdx sb a.1 w) (m.stepTag sb a.1 w) (m.stepSubsetMask sb a.1 w) buf hv b.2 hred
    have hrel := stepConcreteRel_of_coords m.univ m.tagOf m.univ_nodup m.univ_complete
      (m.stepBuf sb) (m.poolMono sb) (m.stepValid sb) (m.pool a.1) (m.pool b.1) hspec.2.1
      (m.stepIdx sb a.1 w) (m.stepTag sb a.1 w) (m.stepSubsetMask sb a.1 w) buf hv b.2 hred
    let post := fun j => liftCoord m.univ m.tagOf (m.stepBuf sb) (m.pool a.1) (m.pool b.1)
      (m.stepIdx sb a.1 w) (m.stepTag sb a.1 w) (m.stepSubsetMask sb a.1 w) a.2 b.2 j (buf j)
    have hpost_eq : post = fun j => liftCoord m.univ m.tagOf (m.stepBuf sb) (m.pool a.1) (m.pool b.1)
        (m.stepIdx sb a.1 w) (m.stepTag sb a.1 w) (m.stepSubsetMask sb a.1 w)
        (countOf m.univ m.tagOf buf) b.2 j (buf j) := by
      rw [hcnt]
    have hpost_cnt : countOf m.univ m.tagOf post = b.2 := by
      rw [hpost_eq]
      exact funext fun j => funext fun t => hcoords.2 j t
    have hnext : m.concrete.next (a.1, buf) (b.1, post) := by
      refine ⟨sb, w, ?_, hspec.2.1, hpost_eq.symm ▸ hrel⟩
      rw [hcnt, hpost_cnt]
      exact hspec.1
    have hvb : m.valid (b.1, post) := m.step_valid (a.1, buf) (b.1, post) hv hnext
    refine ⟨Or.inl ⟨hnext, ?_, ?_⟩, hvb, hpost_cnt⟩
    · change m.constraint b.1 (countOf m.univ m.tagOf post)
      rw [hpost_cnt]; exact hstep.2.1
    · change m.actionConstraint a.1 b.1 (countOf m.univ m.tagOf buf) (countOf m.univ m.tagOf post)
      rw [hcnt, hpost_cnt]; exact hstep.2.2
  · simp only [hstep, ↓reduceDIte]
    have heq : a = b := hab.resolve_left hstep
    subst heq
    exact ⟨Or.inr rfl, hv, hcnt⟩

private def liftTraceOf (τ : Nat → m.RState) (hinit : m.reduced.initial (τ 0)) : Nat → m.CState
  | 0 => Classical.choose ((m.initial_iff (τ 0)).mp hinit)
  | n + 1 => ((τ (n + 1)).1, m.liftBufStep (τ n) (τ (n + 1)) (liftTraceOf τ hinit n).2)

private theorem liftTraceOf_props (τ : Nat → m.RState)
    (hinit : m.toTemporalProjection.admittedInitReduced (τ 0))
    (hstep : ∀ n, m.toTemporalProjection.admittedOrStutterReduced (τ n) (τ (n + 1))) :
    ∀ n, m.valid (m.liftTraceOf τ hinit.1 n) ∧ m.project (m.liftTraceOf τ hinit.1 n) = τ n
  | 0 => by
      have hs0 := Classical.choose_spec ((m.initial_iff (τ 0)).mp hinit.1)
      exact ⟨m.initial_valid _ hs0.1, hs0.2⟩
  | n + 1 => by
      have ⟨hv, hp⟩ := liftTraceOf_props τ hinit hstep n
      have hfst : (m.liftTraceOf τ hinit.1 n).1 = (τ n).1 := congrArg Prod.fst hp
      have hsnd : countOf m.univ m.tagOf (m.liftTraceOf τ hinit.1 n).2 = (τ n).2 := congrArg Prod.snd hp
      have hv' : m.valid ((τ n).1, (m.liftTraceOf τ hinit.1 n).2) := by rw [← hfst]; exact hv
      have hres := m.liftBufStep_sound (τ n) (τ (n + 1)) (hstep n) (m.liftTraceOf τ hinit.1 n).2 hv' hsnd
      exact ⟨hres.2.1, Prod.ext rfl hres.2.2⟩

private theorem liftTraceOf_step (τ : Nat → m.RState)
    (hinit : m.toTemporalProjection.admittedInitReduced (τ 0))
    (hstep : ∀ n, m.toTemporalProjection.admittedOrStutterReduced (τ n) (τ (n + 1))) (n : Nat) :
    m.toTemporalProjection.admittedOrStutterConcrete
      (m.liftTraceOf τ hinit.1 n) (m.liftTraceOf τ hinit.1 (n + 1)) := by
  have ⟨hv, hp⟩ := m.liftTraceOf_props τ hinit hstep n
  have hfst : (m.liftTraceOf τ hinit.1 n).1 = (τ n).1 := congrArg Prod.fst hp
  have hsnd : countOf m.univ m.tagOf (m.liftTraceOf τ hinit.1 n).2 = (τ n).2 := congrArg Prod.snd hp
  cases hσ : m.liftTraceOf τ hinit.1 n with
  | mk c buf =>
    have hc : c = (τ n).1 := by rw [← hfst, hσ]
    subst hc
    have hv' : m.valid ((τ n).1, buf) := hσ ▸ hv
    have hsnd' : countOf m.univ m.tagOf buf = (τ n).2 := by simpa [hσ] using hsnd
    dsimp only [liftTraceOf]
    rw [hσ]
    exact (m.liftBufStep_sound (τ n) (τ (n + 1)) (hstep n) buf hv' hsnd').1

private theorem liftTraceOf_periodic_cycle
    (τ : Nat → m.RState) (P L : Nat)
    (hper : ∀ n, P ≤ n → τ (n + L) = τ n)
    (hinit : m.reduced.initial (τ 0)) :
    ∃ F : Idx → (Elem → Bool) → (Elem → Bool),
      (∀ i, IsMonoOrConst (F i)) ∧
      ∀ base, P ≤ base → (base - P) % L = 0 →
        ∀ i, (m.liftTraceOf τ hinit (base + L)).2 i = F i ((m.liftTraceOf τ hinit base).2 i) :=
  periodic_coord_cycle_map IsMonoOrConst isMonoOrConst_id isMonoOrConst_comp
    τ P L hper m.liftBufStep (fun n => (m.liftTraceOf τ hinit n).2)
    (fun _ => rfl) m.liftBufStep_coord_isMonoOrConst

/-- Every fair reduced lasso `(pref, cyc)` lifts to a genuine concrete fair
lasso closing after at most 2 cycle traversals (`prefixLen = pref.length + cyc.length`,
`cycleLen = cyc.length`) via `IsMonoOrConst` + `eq_of_subset_of_bucketCount_eq`
and `TemporalProjection.reduced_lasso_lifts_of_two_round_closure`. -/
theorem reduced_lasso_lifts
    (lasso : ReducedLasso m)
    (hfair : m.ReducedFairTrace lasso.trace) :
    ∃ cl : ConcreteLasso m.CState,
      cl.prefixLen = lasso.pref.length + lasso.cyc.length ∧
      cl.cycleLen = lasso.cyc.length ∧
      m.ConcreteFairTrace cl.trace ∧
      (∀ n, m.project (cl.trace n) = lasso.trace n) ∧
      (∀ φ, m.evalConcreteLtl φ cl.trace 0 ↔ m.evalReducedLtl φ lasso.trace 0) := by
  let P := lasso.pref.length
  let L := lasso.cyc.length
  let σ := m.liftTraceOf lasso.trace hfair.1.1
  have hprops := m.liftTraceOf_props lasso.trace hfair.1 hfair.2.1
  have hproj : ∀ n, m.project (σ n) = lasso.trace n := fun n => (hprops n).2
  have hinit_σ : m.toTemporalProjection.admittedInitConcrete (σ 0) := by
    have hs0 := Classical.choose_spec ((m.initial_iff (lasso.trace 0)).mp hfair.1.1)
    refine ⟨hs0.1, ?_⟩
    change m.constraint (σ 0).1 (countOf m.univ m.tagOf (σ 0).2)
    have hp0 := hproj 0
    have hc0 : (σ 0).1 = (lasso.trace 0).1 := congrArg Prod.fst hp0
    have hb0 : countOf m.univ m.tagOf (σ 0).2 = (lasso.trace 0).2 := congrArg Prod.snd hp0
    rw [hc0, hb0]; exact hfair.1.2
  have hstep_σ : ∀ n, m.toTemporalProjection.admittedOrStutterConcrete (σ n) (σ (n + 1)) :=
    m.liftTraceOf_step lasso.trace hfair.1 hfair.2.1
  obtain ⟨F, hF_mc, hF_eq⟩ := m.liftTraceOf_periodic_cycle lasso.trace P L lasso.trace_periodic hfair.1.1
  have hclose : σ (P + L + L) = σ (P + L) := by
    apply Prod.ext
    · change (m.project (σ (P + L + L))).1 = (m.project (σ (P + L))).1
      have hp1 := congrArg Prod.fst (hproj (P + L + L))
      have hp2 := congrArg Prod.fst (hproj (P + L))
      rw [hp1, hp2]
      exact congrArg Prod.fst (lasso.trace_periodic (P + L) (by omega))
    · funext i
      have h1 := hF_eq P (Nat.le_refl P) (by simp) i
      have h2 := hF_eq (P + L) (by omega) (by rw [Nat.add_sub_cancel_left, Nat.mod_self]) i
      rcases hF_mc i with hmono | ⟨v, hv⟩
      · have hsub : subset ((σ (P + L)).2 i) ((σ (P + L + L)).2 i) := by
          rw [h2]
          exact hmono ((σ (P + L)).2 i)
        have hcnt_eq : ∀ k, bucketCount m.univ m.tagOf ((σ (P + L)).2 i) k =
            bucketCount m.univ m.tagOf ((σ (P + L + L)).2 i) k := by
          intro k
          have hc1 := congrFun (congrFun (congrArg Prod.snd (hproj (P + L))) i) k
          have hc2 := congrFun (congrFun (congrArg Prod.snd (hproj (P + L + L))) i) k
          have hper := congrFun (congrFun (congrArg Prod.snd (lasso.trace_periodic (P + L) (by omega))) i) k
          exact hc1.trans (hper.symm.trans hc2.symm)
        exact (eq_of_subset_of_bucketCount_eq m.univ m.tagOf m.univ_complete hsub hcnt_eq).symm
      · rw [h2, h1, hv, hv]
  exact m.toTemporalProjection.reduced_lasso_lifts_of_two_round_closure
    lasso hfair σ hinit_σ hstep_σ hproj hclose

end Model
end
end TlxOptimization.MessageCountRule

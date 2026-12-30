/- Domain-independent finite-carrier set and bucket-cardinality prelude
(`TlxOptimization.FiniteBag`), completely independent of `Model` / `System`.

Used by `MessageCountCertificate.lean` and downstream symmetry compositions to
establish exact correspondence between concrete finite subsets `S : α → Bool`
over a duplicate-free finite universe `U : List α` and per-tag bucket counts
`bucketCount U tag S : β → Nat`. -/
set_option autoImplicit false
namespace TlxOptimization.FiniteBag

/-- Pointwise subset inclusion on Boolean-indicator sets. -/
def subset {α : Type} (A B : α → Bool) : Prop :=
  ∀ x, A x = true → B x = true

theorem subset_refl {α : Type} (A : α → Bool) : subset A A :=
  fun _ h => h

theorem subset_trans {α : Type} {A B C : α → Bool}
    (h1 : subset A B) (h2 : subset B C) : subset A C :=
  fun x hx => h2 x (h1 x hx)

/-- Empty Boolean-indicator set. -/
def emptySet {α : Type} : α → Bool :=
  fun _ => false

theorem emptySet_subset {α : Type} (B : α → Bool) : subset emptySet B :=
  fun _ h => Bool.noConfusion h

/-- Insert a single element `m` into `S`. -/
def insertElem {α : Type} [DecidableEq α] (m : α) (S : α → Bool) : α → Bool :=
  fun x => decide (x = m) || S x

theorem subset_insertElem {α : Type} [DecidableEq α] (m : α) (S : α → Bool) :
    subset S (insertElem m S) := by
  intro x hx
  simp [insertElem, hx]

theorem insertElem_subset {α : Type} [DecidableEq α] {m : α} {S B : α → Bool}
    (hm : B m = true) (hS : subset S B) : subset (insertElem m S) B := by
  intro x hx
  simp only [insertElem, Bool.or_eq_true, decide_eq_true_eq] at hx
  rcases hx with rfl | hSx
  · exact hm
  · exact hS x hSx

theorem insertElem_eq_self {α : Type} [DecidableEq α] {m : α} {S : α → Bool}
    (hm : S m = true) : insertElem m S = S := by
  funext x
  simp only [insertElem]
  by_cases hxm : x = m
  · subst hxm; simp [hm]
  · simp [hxm]

/-- Pointwise union of Boolean-indicator sets. -/
def unionSet {α : Type} (A B : α → Bool) : α → Bool :=
  fun x => A x || B x

theorem subset_unionSet_left {α : Type} (A B : α → Bool) : subset A (unionSet A B) := by
  intro x hx
  simp [unionSet, hx]

theorem subset_unionSet_right {α : Type} (A B : α → Bool) : subset B (unionSet A B) := by
  intro x hx
  simp [unionSet, hx]

theorem unionSet_subset {α : Type} {A B C : α → Bool}
    (hA : subset A C) (hB : subset B C) : subset (unionSet A B) C := by
  intro x hx
  simp only [unionSet, Bool.or_eq_true] at hx
  exact hx.elim (hA x) (hB x)

/-- Pointwise set difference `A \ B`. -/
def diffSet {α : Type} (A B : α → Bool) : α → Bool :=
  fun x => A x && !B x

theorem diffSet_subset {α : Type} (A B : α → Bool) : subset (diffSet A B) A := by
  intro x hx
  simp only [diffSet, Bool.and_eq_true] at hx
  exact hx.1

theorem diffSet_disjoint {α : Type} (A B : α → Bool) (x : α) (hB : B x = true) :
    diffSet A B x = false := by
  simp [diffSet, hB]

/-- Increment a single bucket `k` in a count map `c : β → Nat`. -/
def incBucket {β : Type} [DecidableEq β] (c : β → Nat) (k : β) : β → Nat :=
  fun t => if t = k then c t + 1 else c t

/-- Number of elements in `U` belonging to `S` with tag `k`. -/
def bucketCount {α β : Type} [DecidableEq β]
    (U : List α) (tag : α → β) (S : α → Bool) (k : β) : Nat :=
  (U.filter (fun x => S x && decide (tag x = k))).length

theorem bucketCount_empty {α β : Type} [DecidableEq β]
    (U : List α) (tag : α → β) (k : β) :
    bucketCount U tag emptySet k = 0 := by
  simp [bucketCount, emptySet]

private theorem filter_length_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    cases hp : p x with
    | false =>
      cases hq : q x <;> simp [List.filter, hp, hq]
      · exact ih
      · exact Nat.le_succ_of_le ih
    | true =>
      have hq : q x = true := h x hp
      simp [List.filter, hp, hq]
      exact ih

private theorem filter_length_lt_of_imp_and_witness {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) {m : α}
    (hm : m ∈ l) (hp : p m = false) (hq : q m = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.mem_cons] at hm
    rcases hm with rfl | htail
    · simp [List.filter, hp, hq]
      exact Nat.lt_succ_of_le (filter_length_le_of_imp xs p q h)
    · have ih_lt := ih htail
      cases hpx : p x with
      | false =>
        cases hqx : q x <;> simp [List.filter, hpx, hqx]
        · exact ih_lt
        · exact Nat.lt_succ_of_lt ih_lt
      | true =>
        have hqx : q x = true := h x hpx
        simp [List.filter, hpx, hqx]
        exact ih_lt

theorem bucketCount_mono {α β : Type} [DecidableEq β]
    (U : List α) (tag : α → β) {A B : α → Bool} (hsub : subset A B) (k : β) :
    bucketCount U tag A k ≤ bucketCount U tag B k :=
  filter_length_le_of_imp U _ _ (fun x hx => by
    simp only [Bool.and_eq_true] at hx ⊢
    exact ⟨hsub x hx.1, hx.2⟩)

theorem bucketCount_pos_iff {α β : Type} [DecidableEq β]
    (U : List α) (tag : α → β) (S : α → Bool) (k : β) :
    (∃ m, m ∈ U ∧ S m = true ∧ tag m = k) ↔ 0 < bucketCount U tag S k := by
  unfold bucketCount
  constructor
  · rintro ⟨m, hmU, hSm, htm⟩
    have hmem : m ∈ U.filter (fun x => S x && decide (tag x = k)) := by
      rw [List.mem_filter]
      exact ⟨hmU, by simp [hSm, htm]⟩
    cases hfl : U.filter (fun x => S x && decide (tag x = k)) with
    | nil => rw [hfl] at hmem; cases hmem
    | cons _ _ => simp
  · intro hpos
    cases hfl : U.filter (fun x => S x && decide (tag x = k)) with
    | nil => rw [hfl] at hpos; simp at hpos
    | cons m _ =>
      have hmem : m ∈ U.filter (fun x => S x && decide (tag x = k)) := by rw [hfl]; simp
      rw [List.mem_filter] at hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
      exact ⟨m, hmem.1, hmem.2.1, hmem.2.2⟩

theorem exists_fresh_iff_bucketCount_lt {α β : Type} [DecidableEq β]
    (U : List α) (tag : α → β) (hcomplete : ∀ x : α, x ∈ U)
    {R B : α → Bool} (hsub : subset R B) (k : β) :
    (∃ m : α, B m = true ∧ R m = false ∧ tag m = k) ↔
      bucketCount U tag R k < bucketCount U tag B k := by
  constructor
  · rintro ⟨m, hBm, hRm, htm⟩
    unfold bucketCount
    refine filter_length_lt_of_imp_and_witness U _ _ (fun x hx => ?_) (hcomplete m) ?_ ?_
    · simp only [Bool.and_eq_true] at hx ⊢
      exact ⟨hsub x hx.1, hx.2⟩
    · simp [hRm]
    · simp [hBm, htm]
  · intro hlt
    apply Classical.byContradiction
    intro hnone
    have hle : bucketCount U tag B k ≤ bucketCount U tag R k := by
      unfold bucketCount
      refine filter_length_le_of_imp U _ _ (fun x hx => ?_)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
      refine ⟨?_, hx.2⟩
      cases hRx : R x with
      | true => rfl
      | false => exact absurd ⟨x, hx.1, hRx, hx.2⟩ hnone
    omega

private theorem filter_insert_not_mem {α β : Type} [DecidableEq α] [DecidableEq β]
    (l : List α) (tag : α → β) (R : α → Bool) (m : α) (k : β)
    (hnotmem : m ∉ l) :
    l.filter (fun x => insertElem m R x && decide (tag x = k)) =
      l.filter (fun x => R x && decide (tag x = k)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hxm : x ≠ m := fun h => hnotmem (h ▸ List.mem_cons_self)
    have htail : m ∉ xs := fun h => hnotmem (List.mem_cons_of_mem x h)
    have hcond : (insertElem m R x && decide (tag x = k)) = (R x && decide (tag x = k)) := by
      simp [insertElem, hxm]
    simp only [List.filter, hcond]
    rw [ih htail]

theorem bucketCount_insert_fresh {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : List α) (tag : α → β) (hnd : U.Nodup) {m : α} (hmem : m ∈ U)
    {R : α → Bool} (hnot : R m = false) (k : β) :
    bucketCount U tag (insertElem m R) k =
      if tag m = k then bucketCount U tag R k + 1 else bucketCount U tag R k := by
  unfold bucketCount
  induction U with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · rw [List.filter_cons, List.filter_cons]
      rw [filter_insert_not_mem xs tag R m k hnd.1]
      by_cases htk : tag m = k
      · simp [insertElem, hnot, htk]
      · simp [insertElem, hnot, htk]
    · have hxm : x ≠ m := fun h => hnd.1 (h ▸ htail)
      have ih_eq := ih hnd.2 htail
      have hcond : (insertElem m R x && decide (tag x = k)) = (R x && decide (tag x = k)) := by
        simp [insertElem, hxm]
      rw [List.filter_cons, List.filter_cons, hcond]
      cases hkeep : (R x && decide (tag x = k)) with
      | false => simp [ih_eq]
      | true =>
        simp only [↓reduceIte, List.length_cons, ih_eq]
        split <;> omega

theorem bucketCount_insert_fresh_fn {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : List α) (tag : α → β) (hnd : U.Nodup) {m : α} (hmem : m ∈ U)
    {R : α → Bool} (hnot : R m = false) :
    (fun k => bucketCount U tag (insertElem m R) k) = incBucket (bucketCount U tag R) (tag m) := by
  funext k
  rw [bucketCount_insert_fresh U tag hnd hmem hnot k]
  unfold incBucket
  by_cases h : tag m = k
  · subst h; simp
  · have h' : k ≠ tag m := Ne.symm h
    simp [h, h']

theorem eq_of_subset_of_bucketCount_eq {α β : Type} [DecidableEq β]
    (U : List α) (tag : α → β) (hcomplete : ∀ x : α, x ∈ U)
    {A B : α → Bool} (hsub : subset A B)
    (heq : ∀ k, bucketCount U tag A k = bucketCount U tag B k) :
    A = B := by
  funext x
  cases hB : B x with
  | false =>
    cases hA : A x with
    | false => rfl
    | true =>
      have := hsub x hA
      rw [hB] at this
      exact Bool.noConfusion this
  | true =>
    cases hA : A x with
    | true => rfl
    | false =>
      have hlt := (exists_fresh_iff_bucketCount_lt U tag hcomplete hsub (tag x)).mp ⟨x, hB, hA, rfl⟩
      have hsame := heq (tag x)
      omega

private theorem filter_length_partition {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter p).length =
      (l.filter (fun x => p x && q x)).length + (l.filter (fun x => p x && !q x)).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [List.filter, hp, hq] <;> omega

theorem bucketCount_diff_of_subset {α β : Type} [DecidableEq β]
    (U : List α) (tag : α → β) {A B : α → Bool} (hsub : subset A B) (k : β) :
    bucketCount U tag (diffSet B A) k = bucketCount U tag B k - bucketCount U tag A k := by
  unfold bucketCount diffSet
  have hpart := filter_length_partition U (fun x => B x && decide (tag x = k)) A
  have h1 : U.filter (fun x => (B x && decide (tag x = k)) && A x) =
      U.filter (fun x => A x && decide (tag x = k)) := by
    congr 1; funext x
    cases hA : A x with
    | false => simp
    | true => simp [hsub x hA]
  have h2 : U.filter (fun x => (B x && decide (tag x = k)) && !A x) =
      U.filter (fun x => (B x && !A x) && decide (tag x = k)) := by
    congr 1; funext x
    cases B x <;> cases A x <;> cases decide (tag x = k) <;> rfl
  rw [h1, h2] at hpart
  omega

theorem bucketCount_union_disjoint {α β : Type} [DecidableEq β]
    (U : List α) (tag : α → β) {A B : α → Bool}
    (hdisj : ∀ x, A x = true → B x = false) (k : β) :
    bucketCount U tag (unionSet A B) k = bucketCount U tag A k + bucketCount U tag B k := by
  unfold bucketCount unionSet
  have hpart := filter_length_partition U (fun x => (A x || B x) && decide (tag x = k)) A
  have h1 : U.filter (fun x => ((A x || B x) && decide (tag x = k)) && A x) =
      U.filter (fun x => A x && decide (tag x = k)) := by
    congr 1; funext x
    cases A x <;> cases B x <;> cases decide (tag x = k) <;> rfl
  have h2 : U.filter (fun x => ((A x || B x) && decide (tag x = k)) && !A x) =
      U.filter (fun x => B x && decide (tag x = k)) := by
    congr 1; funext x
    cases hA : A x with
    | false => simp
    | true => simp [hdisj x hA]
  rw [h1, h2] at hpart
  exact hpart

private theorem nodup_length_eq_of_mem_iff {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) → l1.length = l2.length
  | [], l2, _, _, hiff => by
    cases l2 with
    | nil => rfl
    | cons y _ => exact absurd ((hiff y).mpr List.mem_cons_self) (by simp)
  | a :: t, l2, hnd1, hnd2, hiff => by
    rw [List.nodup_cons] at hnd1
    have ha2 : a ∈ l2 := (hiff a).mp List.mem_cons_self
    have hnd_e : (l2.erase a).Nodup := hnd2.erase a
    have hiff_e : ∀ x, x ∈ t ↔ x ∈ l2.erase a := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        constructor
        · intro hx; exact absurd hx hnd1.1
        · intro hx; exact absurd hx (List.Nodup.not_mem_erase hnd2)
      · rw [List.mem_erase_of_ne hxa, ← hiff x, List.mem_cons]
        exact ⟨Or.inr, fun h => h.resolve_left hxa⟩
    have hih := nodup_length_eq_of_mem_iff t (l2.erase a) hnd1.2 hnd_e hiff_e
    have hlen_e : (l2.erase a).length = l2.length - 1 := List.length_erase_of_mem ha2
    have hpos : 0 < l2.length := List.length_pos_of_mem ha2
    simp only [List.length_cons, hih, hlen_e]
    omega

/-- Constructive deterministic subset of `B` taking the first `c k` elements of
each `k`-bucket from `U`. -/
def canonicalSubset {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : List α) (tag : α → β) (B : α → Bool) (c : β → Nat) : α → Bool :=
  fun x => B x && decide (x ∈ (U.filter (fun y => B y && decide (tag y = tag x))).take (c (tag x)))

theorem canonicalSubset_subset {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : List α) (tag : α → β) (B : α → Bool) (c : β → Nat) :
    subset (canonicalSubset U tag B c) B := by
  intro x hx
  simp only [canonicalSubset, Bool.and_eq_true] at hx
  exact hx.1

theorem canonicalSubset_bucketCount {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : List α) (tag : α → β) (hnd : U.Nodup) (hcomplete : ∀ x : α, x ∈ U)
    (B : α → Bool) (c : β → Nat) (hle : ∀ k, c k ≤ bucketCount U tag B k) (k : β) :
    bucketCount U tag (canonicalSubset U tag B c) k = c k := by
  let L := U.filter (fun y => B y && decide (tag y = k))
  let R := canonicalSubset U tag B c
  let F := U.filter (fun x => R x && decide (tag x = k))
  have hndF : F.Nodup := hnd.filter _
  have hndL : L.Nodup := hnd.filter _
  have hndT : (L.take (c k)).Nodup := List.Nodup.sublist (List.take_sublist _ _) hndL
  have hiff : ∀ x, x ∈ F ↔ x ∈ L.take (c k) := by
    intro x
    constructor
    · intro hx
      rw [List.mem_filter] at hx
      simp only [R, canonicalSubset, Bool.and_eq_true, decide_eq_true_eq] at hx
      rcases hx with ⟨_, ⟨_, hx_take⟩, htx⟩
      rw [htx] at hx_take
      exact hx_take
    · intro hx
      have hxL : x ∈ L := List.mem_of_mem_take hx
      rw [List.mem_filter] at hxL
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hxL
      rw [List.mem_filter]
      refine ⟨hcomplete x, ?_⟩
      simp only [R, canonicalSubset, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hxL.2.1, hxL.2.2.symm ▸ hx⟩, hxL.2.2⟩
  have hlen : F.length = (L.take (c k)).length := nodup_length_eq_of_mem_iff F (L.take (c k)) hndF hndT hiff
  have htake : (L.take (c k)).length = c k := by
    rw [List.length_take]
    exact Nat.min_eq_left (hle k)
  exact hlen.trans htake

theorem exists_subset_of_counts {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : List α) (tag : α → β) (hnd : U.Nodup) (hcomplete : ∀ x : α, x ∈ U)
    (B : α → Bool) (c : β → Nat) (hle : ∀ k, c k ≤ bucketCount U tag B k) :
    ∃ R : α → Bool, subset R B ∧ ∀ k, bucketCount U tag R k = c k :=
  ⟨canonicalSubset U tag B c, canonicalSubset_subset U tag B c, canonicalSubset_bucketCount U tag hnd hcomplete B c hle⟩

/-- Deterministic first fresh witness in `U` belonging to `B \ R` with tag `k`. -/
def firstFresh {α β : Type} [DecidableEq β]
    (U : List α) (tag : α → β) (B R : α → Bool) (k : β) : Option α :=
  (U.filter (fun x => B x && !R x && decide (tag x = k))).head?

theorem firstFresh_some_of_lt {α β : Type} [DecidableEq β]
    (U : List α) (tag : α → β) (hcomplete : ∀ x : α, x ∈ U)
    {R B : α → Bool} (hsub : subset R B) (k : β)
    (hlt : bucketCount U tag R k < bucketCount U tag B k) :
    ∃ m, firstFresh U tag B R k = some m ∧ B m = true ∧ R m = false ∧ tag m = k := by
  obtain ⟨w, hBw, hRw, htw⟩ := (exists_fresh_iff_bucketCount_lt U tag hcomplete hsub k).mpr hlt
  have hmem : w ∈ U.filter (fun x => B x && !R x && decide (tag x = k)) := by
    rw [List.mem_filter]
    exact ⟨hcomplete w, by simp [hBw, hRw, htw]⟩
  unfold firstFresh
  cases hfl : U.filter (fun x => B x && !R x && decide (tag x = k)) with
  | nil => rw [hfl] at hmem; cases hmem
  | cons m _ =>
    have hm : m ∈ U.filter (fun x => B x && !R x && decide (tag x = k)) := by rw [hfl]; simp
    rw [List.mem_filter] at hm
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hm
    exact ⟨m, rfl, hm.2.1.1, hm.2.1.2, hm.2.2⟩

/-- Bijection invariance of `bucketCount` under paired bijections `(f, g)` on
elements and `(tf, tg)` on tags commuting with `tag`. -/
theorem bucketCount_bijective_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : List α) (tag : α → β) (hnd : U.Nodup) (hcomplete : ∀ x : α, x ∈ U)
    (f g : α → α) (hf_left : ∀ x, g (f x) = x) (hf_right : ∀ x, f (g x) = x)
    (tf tg : β → β) (ht_left : ∀ k, tg (tf k) = k)
    (htag : ∀ x, tag (f x) = tf (tag x))
    (S : α → Bool) (k : β) :
    bucketCount U tag (fun x => S (g x)) (tf k) = bucketCount U tag S k := by
  unfold bucketCount
  let L1 := U.filter (fun y => S (g y) && decide (tag y = tf k))
  let L2 := (U.filter (fun x => S x && decide (tag x = k))).map f
  have hnd1 : L1.Nodup := hnd.filter _
  have hf_inj : Function.Injective f := fun x y hxy => by
    have := congrArg g hxy
    rwa [hf_left x, hf_left y] at this
  have hnd2 : L2.Nodup := (hnd.filter _).map f (fun _ _ hne h => hne (hf_inj h))
  have hiff : ∀ y, y ∈ L1 ↔ y ∈ L2 := by
    intro y
    constructor
    · intro hy
      rw [List.mem_filter] at hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
      rw [List.mem_map]
      refine ⟨g y, ?_, hf_right y⟩
      rw [List.mem_filter]
      refine ⟨hcomplete (g y), ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hy.2.1, ?_⟩
      have hty : tf (tag (g y)) = tf k := by
        rw [← htag (g y), hf_right y, hy.2.2]
      have := congrArg tg hty
      rwa [ht_left, ht_left] at this
    · intro hy
      rw [List.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [List.mem_filter] at hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      rw [List.mem_filter]
      refine ⟨hcomplete (f x), ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, hf_left, htag]
      exact ⟨hx.2.1, congrArg tf hx.2.2⟩
  have hlen : L1.length = L2.length := nodup_length_eq_of_mem_iff L1 L2 hnd1 hnd2 hiff
  simpa [L2] using hlen

/-- Cartesian product of two lists. -/
def prodList {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x, y)))

theorem mem_prodList {α β : Type} {xs : List α} {ys : List β} {p : α × β} :
    p ∈ prodList xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  unfold prodList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hp⟩
    rw [List.mem_map] at hp
    rcases hp with ⟨y, hy, rfl⟩
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    refine ⟨p.1, hx, ?_⟩
    rw [List.mem_map]
    exact ⟨p.2, hy, rfl⟩

theorem prodList_nodup {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (prodList xs ys).Nodup := by
  unfold prodList
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hx
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hy.map (fun y => (a, y)) (fun _ _ hne h => hne (congrArg Prod.snd h)), ih hx.2, ?_⟩
    intro p hp1 q hp2 hpq
    subst hpq
    rw [List.mem_map] at hp1
    rcases hp1 with ⟨y, _, rfl⟩
    have hmem : (a, y) ∈ prodList t ys := hp2
    exact hx.1 (mem_prodList.mp hmem).1

end TlxOptimization.FiniteBag

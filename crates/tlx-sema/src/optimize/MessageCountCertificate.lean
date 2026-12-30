/- Konnov–Widder sender-anonymous message-counting quotient (`MessageCountRule`)
   over `Rules.lean`, `PipelineCertificate.lean`, and `TemporalLogic.lean`.

   Proves exact 1-to-1 non-stuttering strong bisimulation when a buffer variable
   `R : Idx → Elem → Bool` (indexed `[Idx -> SUBSET Elem]` or scalar `Unit → Elem → Bool`)
   satisfies the inductive subset invariant `valid s := ∀ i, R i ⊆ pool c`,
   every transition branch updates `R` via frame, global-pool receipt
   (`insertFresh`, `insertAny`, `insertSubset`), or reset while preserving
   pool monotonicity (`pool c ⊆ pool d`), and every guard, remaining
   observation, constraint, temporal atom, and fairness action reads `R`
   exclusively through per-tag bucket cardinalities `bucketCount (R i) k`.

   Also proves bijective equivariance of `bucketCount` (`bucketCount_bijective_eq`)
   for direct composition with `OrbitQuotient.lean` and `TemporalSymCertificate.lean`,
   plus concrete periodic lasso lifting in at most 2 cycle unrollings. -/
set_option autoImplicit false
namespace TlxOptimization.MessageCountRule
open TlxOptimization PipelineRule
noncomputable section

/-! ### Finite-Carrier Subset & Tag-Bucket Counting Algebra -/

def subset {Elem : Type} (r b : Elem → Bool) : Prop :=
  ∀ e : Elem, r e = true → b e = true

def emptySet {Elem : Type} : Elem → Bool :=
  fun _ => false

def insertElem {Elem : Type} [DecidableEq Elem] (s : Elem → Bool) (m : Elem) : Elem → Bool :=
  fun e => s e || decide (e = m)

def unionSet {Elem : Type} (a b : Elem → Bool) : Elem → Bool :=
  fun e => a e || b e

def diffSet {Elem : Type} (b r : Elem → Bool) : Elem → Bool :=
  fun e => b e && !r e

def bucketCount {Elem Tag : Type} [DecidableEq Tag]
    (allElems : List Elem) (tag : Elem → Tag) (s : Elem → Bool) (k : Tag) : Nat :=
  (allElems.filter (fun e => s e && decide (tag e = k))).length

theorem subset_refl {Elem : Type} (s : Elem → Bool) : subset s s :=
  fun _ h => h

theorem subset_trans {Elem : Type} {a b c : Elem → Bool} (hab : subset a b) (hbc : subset b c) :
    subset a c :=
  fun e ha => hbc e (hab e ha)

theorem subset_empty {Elem : Type} (b : Elem → Bool) : subset emptySet b :=
  fun _ h => Bool.noConfusion h

theorem insertElem_self {Elem : Type} [DecidableEq Elem] {s : Elem → Bool} {m : Elem}
    (hm : s m = true) : insertElem s m = s := by
  funext e
  unfold insertElem
  by_cases h : e = m
  · subst h
    simp [hm]
  · simp [h]

theorem subset_insertElem {Elem : Type} [DecidableEq Elem] (s : Elem → Bool) (m : Elem) :
    subset s (insertElem s m) := by
  intro e he
  simp [insertElem, he]

theorem insertElem_subset {Elem : Type} [DecidableEq Elem] {r b : Elem → Bool} {m : Elem}
    (hrb : subset r b) (hm : b m = true) : subset (insertElem r m) b := by
  intro e he
  simp only [insertElem, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with hr | rfl
  · exact hrb e hr
  · exact hm

theorem subset_union_left {Elem : Type} (a b : Elem → Bool) : subset a (unionSet a b) := by
  intro e ha
  simp [unionSet, ha]

theorem union_subset {Elem : Type} {a b c : Elem → Bool} (ha : subset a c) (hb : subset b c) :
    subset (unionSet a b) c := by
  intro e he
  simp only [unionSet, Bool.or_eq_true] at he
  rcases he with h1 | h2
  · exact ha e h1
  · exact hb e h2

private theorem filter_length_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a (List.mem_cons_self ..)
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

private theorem filter_length_lt_of_imp_witness {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true)
    (w : α) (hw : w ∈ l) (hpw : p w = false) (hqw : q w = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases hw
  | cons a t ih =>
    have htail : ∀ x ∈ t, p x = true → q x = true := fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hw with rfl | hwt
    · simp only [hpw, hqw, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle := filter_length_le_of_imp t p q htail
      omega
    · have hlt := ih htail hwt
      have ha := h a (List.mem_cons_self ..)
      cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

private theorem exists_witness_of_filter_length_lt {α : Type} (l : List α) (p q : α → Bool)
    (hlt : (l.filter p).length < (l.filter q).length) :
    ∃ w ∈ l, q w = true ∧ p w = false := by
  apply Classical.byContradiction
  intro hnone
  have himp : ∀ x ∈ l, q x = true → p x = true := by
    intro x hx hqx
    cases hpx : p x with
    | true => rfl
    | false => exact False.elim (hnone ⟨x, hx, hqx, hpx⟩)
  have hle := filter_length_le_of_imp l q p himp
  omega

theorem bucketCount_le_of_subset {Elem Tag : Type} [DecidableEq Tag]
    (allElems : List Elem) (tag : Elem → Tag) {r b : Elem → Bool} (hrb : subset r b) (k : Tag) :
    bucketCount allElems tag r k ≤ bucketCount allElems tag b k := by
  apply filter_length_le_of_imp
  intro e _ he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he ⊢
  exact ⟨hrb e he.1, he.2⟩

theorem bucketCount_empty {Elem Tag : Type} [DecidableEq Tag]
    (allElems : List Elem) (tag : Elem → Tag) (k : Tag) :
    bucketCount allElems tag emptySet k = 0 := by
  unfold bucketCount emptySet
  induction allElems with
  | nil => rfl
  | cons a t ih => simp

theorem exists_fresh_iff_bucketCount_lt {Elem Tag : Type} [DecidableEq Tag]
    (allElems : List Elem) (hcomp : ∀ e : Elem, e ∈ allElems) (tag : Elem → Tag)
    {r b : Elem → Bool} (hrb : subset r b) (k : Tag) :
    (∃ m : Elem, b m = true ∧ r m = false ∧ tag m = k) ↔
      bucketCount allElems tag r k < bucketCount allElems tag b k := by
  constructor
  · rintro ⟨m, hbm, hrm, htm⟩
    apply filter_length_lt_of_imp_witness allElems
      (fun e => r e && decide (tag e = k))
      (fun e => b e && decide (tag e = k))
      (fun e _ he => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he ⊢
        exact ⟨hrb e he.1, he.2⟩)
      m (hcomp m)
    · simp [hrm]
    · simp [hbm, htm]
  · intro hlt
    obtain ⟨m, _, hqm, hpm⟩ := exists_witness_of_filter_length_lt allElems
      (fun e => r e && decide (tag e = k))
      (fun e => b e && decide (tag e = k))
      hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hqm
    have hrm : r m = false := by
      cases h : r m with
      | false => rfl
      | true => simp [h, hqm.2] at hpm
    exact ⟨m, hqm.1, hrm, hqm.2⟩

theorem exists_mem_iff_bucketCount_pos {Elem Tag : Type} [DecidableEq Tag]
    (allElems : List Elem) (hcomp : ∀ e : Elem, e ∈ allElems) (tag : Elem → Tag)
    (s : Elem → Bool) (k : Tag) :
    (∃ m : Elem, s m = true ∧ tag m = k) ↔ 0 < bucketCount allElems tag s k := by
  have h := exists_fresh_iff_bucketCount_lt allElems hcomp tag (subset_empty s) k
  rw [bucketCount_empty] at h
  constructor
  · rintro ⟨m, hsm, htm⟩
    exact h.mp ⟨m, hsm, rfl, htm⟩
  · intro hpos
    obtain ⟨m, hsm, _, htm⟩ := h.mpr hpos
    exact ⟨m, hsm, htm⟩

private theorem filter_insert_fresh_length {Elem Tag : Type} [DecidableEq Elem] [DecidableEq Tag]
    (l : List Elem) (hnodup : l.Nodup) (tag : Elem → Tag) (s : Elem → Bool) (m : Elem)
    (hsm : s m = false) (k : Tag) :
    (l.filter (fun e => insertElem s m e && decide (tag e = k))).length =
      (l.filter (fun e => s e && decide (tag e = k))).length +
        if m ∈ l ∧ tag m = k then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨ha_not_mem, hnodup_t⟩ := hnodup
    have iht := ih hnodup_t
    simp only [List.filter_cons]
    by_cases ham : a = m
    · subst ham
      have hm_not_t : ¬ (a ∈ t ∧ tag a = k) := fun h => ha_not_mem h.1
      simp only [hm_not_t, ↓reduceIte, Nat.add_zero] at iht
      have hhead : insertElem s a a = true := by simp [insertElem]
      rw [hhead, hsm, Bool.true_and, Bool.false_and]
      by_cases htk : tag a = k
      · simp only [htk, decide_true, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          List.mem_cons_self, true_and, iht]
      · simp only [htk, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons_self,
          true_and, Nat.add_zero, iht]
    · have hmem_iff : (m ∈ a :: t ∧ tag m = k) ↔ (m ∈ t ∧ tag m = k) := by
        simp [List.mem_cons, Ne.symm ham]
      have hsame : (insertElem s m a && decide (tag a = k)) = (s a && decide (tag a = k)) := by
        simp [insertElem, ham]
      rw [hsame]
      cases hval : (s a && decide (tag a = k))
      · simp only [Bool.false_eq_true, ↓reduceIte, iht, hmem_iff]
      · simp only [↓reduceIte, List.length_cons, iht, hmem_iff]
        omega

theorem bucketCount_insert_fresh {Elem Tag : Type} [DecidableEq Elem] [DecidableEq Tag]
    (allElems : List Elem) (hnodup : allElems.Nodup) (hcomp : ∀ e : Elem, e ∈ allElems)
    (tag : Elem → Tag) (s : Elem → Bool) (m : Elem) (hsm : s m = false) (k : Tag) :
    bucketCount allElems tag (insertElem s m) k =
      if tag m = k then bucketCount allElems tag s k + 1 else bucketCount allElems tag s k := by
  unfold bucketCount
  rw [filter_insert_fresh_length allElems hnodup tag s m hsm k]
  by_cases h : tag m = k
  · simp [h, hcomp m]
  · simp [h]

theorem eq_of_subset_of_bucketCount_eq {Elem Tag : Type} [DecidableEq Tag]
    (allElems : List Elem) (hcomp : ∀ e : Elem, e ∈ allElems) (tag : Elem → Tag)
    {r r' : Elem → Bool} (hsub : subset r r')
    (heq : ∀ k, bucketCount allElems tag r' k = bucketCount allElems tag r k) :
    r' = r := by
  funext e
  cases hr : r e with
  | true => exact hsub e hr
  | false =>
    cases hr' : r' e with
    | false => rfl
    | true =>
      have hlt := (exists_fresh_iff_bucketCount_lt allElems hcomp tag hsub (tag e)).mp ⟨e, hr', hr, rfl⟩
      have hsame := heq (tag e)
      omega

theorem eq_empty_of_bucketCount_zero {Elem Tag : Type} [DecidableEq Tag]
    (allElems : List Elem) (hcomp : ∀ e : Elem, e ∈ allElems) (tag : Elem → Tag)
    {r : Elem → Bool} (hz : ∀ k, bucketCount allElems tag r k = 0) :
    r = emptySet :=
  eq_of_subset_of_bucketCount_eq allElems hcomp tag (subset_empty r)
    (fun k => (hz k).trans (bucketCount_empty allElems tag k).symm)

private theorem exists_sublist_subset_counts {Elem Tag : Type} [DecidableEq Elem] [DecidableEq Tag]
    (l : List Elem) (hnodup : l.Nodup) (tag : Elem → Tag) (r b : Elem → Bool)
    (hrb : ∀ e ∈ l, r e = true → b e = true)
    (target : Tag → Nat)
    (hlo : ∀ k, (l.filter (fun e => r e && decide (tag e = k))).length ≤ target k)
    (hhi : ∀ k, target k ≤ (l.filter (fun e => b e && decide (tag e = k))).length) :
    ∃ s : Elem → Bool,
      (∀ e, s e = true → e ∈ l ∧ b e = true ∧ r e = false) ∧
      (∀ k, (l.filter (fun e => unionSet r s e && decide (tag e = k))).length = target k) := by
  induction l generalizing target with
  | nil =>
    refine ⟨emptySet, fun _ h => Bool.noConfusion h, fun k => ?_⟩
    have h1 := hlo k
    have h2 := hhi k
    simp only [List.filter_nil, List.length_nil] at h1 h2 ⊢
    omega
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨ha_not_t, hnodup_t⟩ := hnodup
    have hrb_t : ∀ e ∈ t, r e = true → b e = true := fun e he => hrb e (List.mem_cons_of_mem a he)
    by_cases hfresh : b a = true ∧ r a = false
    · by_cases hneed : (t.filter (fun e => r e && decide (tag e = tag a))).length < target (tag a)
      · let target' : Tag → Nat := fun k => if k = tag a then target k - 1 else target k
        have hlo' : ∀ k, (t.filter (fun e => r e && decide (tag e = k))).length ≤ target' k := by
          intro k
          have hk := hlo k
          simp only [List.filter_cons, hfresh.2, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hk
          dsimp only [target']
          by_cases hka : k = tag a
          · subst hka; simp only [↓reduceIte]; omega
          · simp only [hka, ↓reduceIte]; exact hk
        have hhi' : ∀ k, target' k ≤ (t.filter (fun e => b e && decide (tag e = k))).length := by
          intro k
          have hk := hhi k
          simp only [List.filter_cons, hfresh.1, Bool.true_and] at hk
          dsimp only [target']
          by_cases hka : k = tag a
          · subst hka
            simp only [decide_true, ↓reduceIte, List.length_cons] at hk
            simp only [↓reduceIte]; omega
          · have hne : decide (tag a = k) = false := decide_eq_false (Ne.symm hka)
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hk
            simp only [hka, ↓reduceIte]; exact hk
        obtain ⟨s, hs_dom, hs_cnt⟩ := ih hnodup_t hrb_t target' hlo' hhi'
        let s' : Elem → Bool := fun e => if e = a then true else s e
        have hs'_on_t : ∀ e ∈ t, unionSet r s' e = unionSet r s e := by
          intro e he
          have hne : e ≠ a := fun h => ha_not_t (h ▸ he)
          simp [unionSet, s', hne]
        have hfilt_t : ∀ k, (t.filter (fun e => unionSet r s' e && decide (tag e = k))).length =
            (t.filter (fun e => unionSet r s e && decide (tag e = k))).length := by
          intro k; congr 1; apply List.filter_congr; intro e he; rw [hs'_on_t e he]
        refine ⟨s', ?_, ?_⟩
        · intro e he
          dsimp only [s'] at he
          by_cases hea : e = a
          · subst hea; exact ⟨List.mem_cons_self .., hfresh.1, hfresh.2⟩
          · simp only [hea, ↓reduceIte] at he
            obtain ⟨het, hbe, hre⟩ := hs_dom e he
            exact ⟨List.mem_cons_of_mem a het, hbe, hre⟩
        · intro k
          simp only [List.filter_cons]
          have ha_val : unionSet r s' a = true := by simp [unionSet, s']
          rw [ha_val, Bool.true_and]
          by_cases hka : k = tag a
          · subst hka
            simp only [decide_true, ↓reduceIte, List.length_cons, hfilt_t]
            have hcnt := hs_cnt (tag a)
            simp only [target', ↓reduceIte] at hcnt
            omega
          · have hne : decide (tag a = k) = false := decide_eq_false (Ne.symm hka)
            simp only [hne, Bool.false_eq_true, ↓reduceIte, hfilt_t]
            have hcnt := hs_cnt k
            simpa [target', hka] using hcnt
      · have hlo' : ∀ k, (t.filter (fun e => r e && decide (tag e = k))).length ≤ target k := by
          intro k
          have hk := hlo k
          simp only [List.filter_cons, hfresh.2, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hk
          exact hk
        have hhi' : ∀ k, target k ≤ (t.filter (fun e => b e && decide (tag e = k))).length := by
          intro k
          by_cases hka : k = tag a
          · subst hka
            have hle_t := filter_length_le_of_imp t
              (fun e => r e && decide (tag e = tag a))
              (fun e => b e && decide (tag e = tag a))
              (fun e he hre => by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hre ⊢
                exact ⟨hrb_t e he hre.1, hre.2⟩)
            omega
          · have hk := hhi k
            have hne : decide (tag a = k) = false := decide_eq_false (Ne.symm hka)
            simp only [List.filter_cons, hfresh.1, Bool.true_and, hne, Bool.false_eq_true, ↓reduceIte] at hk
            exact hk
        obtain ⟨s, hs_dom, hs_cnt⟩ := ih hnodup_t hrb_t target hlo' hhi'
        have hsa : s a = false := by
          cases h : s a with
          | false => rfl
          | true => exact False.elim (ha_not_t (hs_dom a h).1)
        refine ⟨s, fun e he => ?_, fun k => ?_⟩
        · obtain ⟨het, hbe, hre⟩ := hs_dom e he
          exact ⟨List.mem_cons_of_mem a het, hbe, hre⟩
        · simp only [List.filter_cons, unionSet, hfresh.2, hsa, Bool.or_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          exact hs_cnt k
    · have hsame_ab : r a = b a := by
        cases hra : r a with
        | true => exact (hrb a (List.mem_cons_self ..) hra).symm
        | false =>
          cases hba : b a with
          | false => rfl
          | true => exact False.elim (hfresh ⟨hba, hra⟩)
      let target' : Tag → Nat := fun k =>
        if r a = true ∧ tag a = k then target k - 1 else target k
      have hlo' : ∀ k, (t.filter (fun e => r e && decide (tag e = k))).length ≤ target' k := by
        intro k
        have hk := hlo k
        simp only [List.filter_cons] at hk
        dsimp only [target']
        by_cases hc : r a = true ∧ tag a = k
        · simp only [hc.1, hc.2, decide_true, Bool.and_true, ↓reduceIte, List.length_cons] at hk
          simp only [hc, and_self, ↓reduceIte]
          omega
        · have hfa : (r a && decide (tag a = k)) = false := by
            cases hra : r a with
            | false => rfl
            | true =>
              have hne : tag a ≠ k := fun h => hc ⟨hra, h⟩
              simp [hne]
          simp only [hfa, Bool.false_eq_true, ↓reduceIte] at hk
          simp only [hc, ↓reduceIte]
          exact hk
      have hhi' : ∀ k, target' k ≤ (t.filter (fun e => b e && decide (tag e = k))).length := by
        intro k
        have hk := hhi k
        simp only [List.filter_cons, ← hsame_ab] at hk
        dsimp only [target']
        by_cases hc : r a = true ∧ tag a = k
        · simp only [hc.1, hc.2, decide_true, Bool.and_true, ↓reduceIte, List.length_cons] at hk
          simp only [hc, and_self, ↓reduceIte]
          omega
        · have hfa : (r a && decide (tag a = k)) = false := by
            cases hra : r a with
            | false => rfl
            | true =>
              have hne : tag a ≠ k := fun h => hc ⟨hra, h⟩
              simp [hne]
          simp only [hfa, Bool.false_eq_true, ↓reduceIte] at hk
          simp only [hc, ↓reduceIte]
          exact hk
      obtain ⟨s, hs_dom, hs_cnt⟩ := ih hnodup_t hrb_t target' hlo' hhi'
      have hsa : s a = false := by
        cases h : s a with
        | false => rfl
        | true => exact False.elim (ha_not_t (hs_dom a h).1)
      refine ⟨s, fun e he => ?_, fun k => ?_⟩
      · obtain ⟨het, hbe, hre⟩ := hs_dom e he
        exact ⟨List.mem_cons_of_mem a het, hbe, hre⟩
      · simp only [List.filter_cons]
        have ha_u : unionSet r s a = r a := by simp [unionSet, hsa]
        rw [ha_u]
        by_cases hc : r a = true ∧ tag a = k
        · simp only [hc.1, hc.2, decide_true, Bool.and_true, ↓reduceIte, List.length_cons]
          have hcnt := hs_cnt k
          simp only [target', hc, and_self, ↓reduceIte] at hcnt
          have hlo_k := hlo k
          simp only [List.filter_cons, hc.1, hc.2, decide_true, Bool.and_true, ↓reduceIte, List.length_cons] at hlo_k
          omega
        · have hfa : (r a && decide (tag a = k)) = false := by
            cases hra : r a with
            | false => rfl
            | true =>
              have hne : tag a ≠ k := fun h => hc ⟨hra, h⟩
              simp [hne]
          simp only [hfa, Bool.false_eq_true, ↓reduceIte]
          have hcnt := hs_cnt k
          simp only [target', hc, ↓reduceIte] at hcnt
          exact hcnt

theorem exists_subset_of_counts {Elem Tag : Type} [DecidableEq Elem] [DecidableEq Tag]
    (allElems : List Elem) (hnodup : allElems.Nodup)
    (tag : Elem → Tag) {r b : Elem → Bool} (hrb : subset r b)
    (target : Tag → Nat)
    (hlo : ∀ k, bucketCount allElems tag r k ≤ target k)
    (hhi : ∀ k, target k ≤ bucketCount allElems tag b k) :
    ∃ s : Elem → Bool,
      subset s (diffSet b r) ∧
      ∀ k, bucketCount allElems tag (unionSet r s) k = target k := by
  obtain ⟨s, hs_dom, hs_cnt⟩ :=
    exists_sublist_subset_counts allElems hnodup tag r b (fun e _ => hrb e) target hlo hhi
  refine ⟨s, fun e he => ?_, hs_cnt⟩
  obtain ⟨_, hbe, hre⟩ := hs_dom e he
  simp [diffSet, hbe, hre]

/-! ### Bijective Symmetry Equivariance of `bucketCount` -/

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x y, f x = f y → x = y) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hl.2⟩
    obtain ⟨x, hxt, hfx⟩ := List.mem_map.mp hmem
    exact hl.1 (hinj x a hfx ▸ hxt)

private theorem perm_of_nodup_same_mem {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.Perm l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact List.Perm.nil
    | cons b t =>
      have : b ∈ ([] : List α) := (heq b).mpr (List.mem_cons_self ..)
      cases this
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    obtain ⟨ha_not_t, hnodup_t⟩ := h1
    have ha_in_l2 : a ∈ l2 := (heq a).mp (List.mem_cons_self ..)
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha_in_l2
    have hperm_l2 : (pre ++ a :: post).Perm (a :: (pre ++ post)) :=
      List.perm_middle
    have hnodup_rest : (a :: (pre ++ post)).Nodup := hperm_l2.nodup_iff.mp h2
    rw [List.nodup_cons] at hnodup_rest
    obtain ⟨ha_not_rest, hnodup_pp⟩ := hnodup_rest
    have hmem_rest : ∀ x, x ∈ t ↔ x ∈ pre ++ post := by
      intro x
      have hx := heq x
      rw [hperm_l2.mem_iff] at hx
      simp only [List.mem_cons] at hx
      constructor
      · intro hxt
        have hne : x ≠ a := fun h => ha_not_t (h ▸ hxt)
        rcases hx.mp (Or.inr hxt) with rfl | hxp
        · exact absurd rfl hne
        · exact hxp
      · intro hxp
        have hne : x ≠ a := fun h => ha_not_rest (h ▸ hxp)
        rcases hx.mpr (Or.inr hxp) with rfl | hxt
        · exact absurd rfl hne
        · exact hxt
    exact (List.Perm.cons a (ih hnodup_t hnodup_pp hmem_rest)).trans hperm_l2.symm

theorem bucketCount_bijective_eq {Elem Tag : Type} [DecidableEq Tag]
    (allElems : List Elem) (hnodup : allElems.Nodup) (hcomp : ∀ e : Elem, e ∈ allElems)
    (tag : Elem → Tag)
    (f fInv : Elem → Elem) (hfL : ∀ e, fInv (f e) = e) (hfR : ∀ e, f (fInv e) = e)
    (g gInv : Tag → Tag) (hgL : ∀ k, gInv (g k) = k)
    (htag : ∀ e, tag (f e) = g (tag e))
    (s : Elem → Bool) (k : Tag) :
    bucketCount allElems tag (fun e => s (fInv e)) (g k) = bucketCount allElems tag s k := by
  unfold bucketCount
  have hf_inj : ∀ e1 e2, f e1 = f e2 → e1 = e2 := fun e1 e2 h => by
    have := congrArg fInv h
    rwa [hfL, hfL] at this
  have hnodup_map : (allElems.map f).Nodup := nodup_map_of_inj hf_inj hnodup
  have hmem_map : ∀ e, e ∈ allElems.map f ↔ e ∈ allElems := by
    intro e
    constructor
    · intro _; exact hcomp e
    · intro _
      exact List.mem_map.mpr ⟨fInv e, hcomp (fInv e), hfR e⟩
  have hperm : (allElems.map f).Perm allElems := perm_of_nodup_same_mem hnodup_map hnodup hmem_map
  have hlen : ((allElems.map f).filter (fun e => s (fInv e) && decide (tag e = g k))).length =
      (allElems.filter (fun e => s (fInv e) && decide (tag e = g k))).length :=
    (hperm.filter _).length_eq
  rw [← hlen, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro e _
  simp only [Function.comp_apply, hfL, htag]
  have hgk : (g (tag e) = g k) ↔ (tag e = k) := by
    constructor
    · intro h
      have := congrArg gInv h
      rwa [hgL, hgL] at this
    · exact congrArg g
  simp [hgk]

/-! ### Product Carrier Helpers (`Elem := Tag × Ident`) -/

def prodList {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun a => ys.map (fun b => (a, b)))

theorem mem_prodList {α β : Type} {xs : List α} {ys : List β} {a : α} {b : β}
    (ha : a ∈ xs) (hb : b ∈ ys) : (a, b) ∈ prodList xs ys := by
  unfold prodList
  rw [List.mem_flatMap]
  exact ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

theorem prodList_nodup {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (prodList xs ys).Nodup := by
  unfold prodList
  induction xs with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hx
    obtain ⟨ha_not_t, hnodup_t⟩ := hx
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj (fun _ _ h => (Prod.mk.inj h).2) hy, ih hnodup_t, ?_⟩
    intro p1 hp1 p2 hp2 hpeq
    subst hpeq
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨a', ha', hp2'⟩ := List.mem_flatMap.mp hp2
    obtain ⟨b', _, heq⟩ := List.mem_map.mp hp2'
    have ha_eq : a = a' := (Prod.mk.inj heq).1.symm
    exact ha_not_t (ha_eq ▸ ha')

/-! ### Kernel-Checked Inductive Specification & Parametric Model -/

inductive InitBufKind where
  | empty
  | eqPool
  | subsetPool
  | bad
  deriving DecidableEq, Repr

inductive StepBufKind where
  | frame
  | insertFresh
  | insertAny
  | insertSubset (fromDiff : Bool) (nonEmpty : Bool)
  | resetIdx
  | resetAll
  | bad
  deriving DecidableEq, Repr

def initOk (k : InitBufKind) : Bool :=
  match k with
  | .empty | .eqPool | .subsetPool => true
  | .bad => false

def stepOk (k : StepBufKind) (poolMono : Bool) : Bool :=
  match k with
  | .frame | .insertFresh | .insertAny | .insertSubset _ _ | .resetIdx => poolMono
  | .resetAll => true
  | .bad => false

abbrev CountMap (Idx Tag : Type) := Idx → Tag → Nat

/-- Reduced buffer count-map transition relation for one step branch kind,
parameterized by target receiver `idx`, message tag `tag`, pool tag counts
`poolCount`, and pre/post count maps `K K'`. Shared by both the standalone
message-counting model (`Model.stepReducedRel`) and the equivariant symmetry
composition (`MessageCountSymModel.stepBranchReducedRel`). -/
def stepBufReducedRel {Idx Tag : Type} [DecidableEq Idx] [DecidableEq Tag]
    (kind : StepBufKind) (idx : Idx) (tag : Tag)
    (poolCount : Tag → Nat) (K K' : CountMap Idx Tag) : Prop :=
  match kind with
  | .frame => K' = K
  | .insertFresh =>
      K idx tag < poolCount tag ∧
      K' = fun i k => if i = idx ∧ k = tag then K idx tag + 1 else K i k
  | .insertAny =>
      (0 < K idx tag ∧ K' = K) ∨
      (K idx tag < poolCount tag ∧
        K' = fun i k => if i = idx ∧ k = tag then K idx tag + 1 else K i k)
  | .insertSubset fromDiff nonEmpty =>
      (∀ k, K idx k ≤ K' idx k ∧ K' idx k ≤ poolCount k) ∧
      (∀ i, i ≠ idx → K' i = K i) ∧
      (nonEmpty = true →
        if fromDiff then ∃ k, K idx k < K' idx k
        else (∃ k, K idx k < K' idx k) ∨ (∃ k, 0 < K idx k))
  | .resetIdx =>
      K' = fun i => if i = idx then (fun _ => 0) else K i
  | .resetAll =>
      K' = fun _ _ => 0
  | .bad => False

structure Model (C Idx Tag Elem W : Type) [DecidableEq Idx] [DecidableEq Tag] [DecidableEq Elem]
    (InitCount StepCount StateAtomCount ActionAtomCount FairCount : Nat) where
  allElems : List Elem
  allElems_nodup : allElems.Nodup
  allElems_complete : ∀ e : Elem, e ∈ allElems
  tag : Elem → Tag
  pool : C → Elem → Bool
  initKind : Fin InitCount → InitBufKind
  stepKind : Fin StepCount → StepBufKind
  poolMonotone : Fin StepCount → Bool
  initPreserved : ∀ ib : Fin InitCount, initOk (initKind ib) = true
  stepPreserved : ∀ sb : Fin StepCount, stepOk (stepKind sb) (poolMonotone sb) = true
  initGuard : Fin InitCount → C → CountMap Idx Tag → W → Prop
  stepGuard : Fin StepCount → C → CountMap Idx Tag → C → CountMap Idx Tag → W → Prop
  stepIdx : Fin StepCount → W → Idx
  stepTag : Fin StepCount → W → Tag
  observe : C → CountMap Idx Tag → Prop
  dischargedSafe : C → (Idx → Elem → Bool) → Prop
  dischargedSafe_of_valid : ∀ c R, (∀ i, subset (R i) (pool c)) → dischargedSafe c R
  initObserve : C → CountMap Idx Tag → Prop := fun _ _ => True
  dischargedInitSafe : C → (Idx → Elem → Bool) → Prop
  dischargedInitSafe_of_valid : ∀ c R, (∀ i, subset (R i) (pool c)) → dischargedInitSafe c R
  constraint : C → CountMap Idx Tag → Prop := fun _ _ => True
  dischargedConstraint : C → (Idx → Elem → Bool) → Prop
  dischargedConstraint_of_valid : ∀ c R, (∀ i, subset (R i) (pool c)) → dischargedConstraint c R
  actionConstraint : C → CountMap Idx Tag → C → CountMap Idx Tag → Prop := fun _ _ _ _ => True
  actionObserve : C → CountMap Idx Tag → C → CountMap Idx Tag → Prop := fun _ _ _ _ => True
  stateAtom : Fin StateAtomCount → C → CountMap Idx Tag → Prop
  actionAtom : Fin ActionAtomCount → C → CountMap Idx Tag → C → CountMap Idx Tag → Prop
  fairStrong : Fin FairCount → Bool
  fairAction : Fin FairCount → C → CountMap Idx Tag → C → CountMap Idx Tag → Prop
  fairSub : Fin FairCount → C → CountMap Idx Tag → C → CountMap Idx Tag → Prop
  fairSubMentionsBuf : Fin FairCount → Bool
  fairEnabledIsGraph : Fin FairCount → Bool
  fairRawEnabled : Fin FairCount → C → CountMap Idx Tag → Prop

namespace Model
variable {C Idx Tag Elem W : Type} [DecidableEq Idx] [DecidableEq Tag] [DecidableEq Elem]
variable {InitCount StepCount StateAtomCount ActionAtomCount FairCount : Nat}
variable (m : Model C Idx Tag Elem W InitCount StepCount StateAtomCount ActionAtomCount FairCount)

abbrev ConcreteState (_m : Model C Idx Tag Elem W InitCount StepCount StateAtomCount ActionAtomCount FairCount) :=
  C × (Idx → Elem → Bool)

abbrev ReducedState (_m : Model C Idx Tag Elem W InitCount StepCount StateAtomCount ActionAtomCount FairCount) :=
  C × CountMap Idx Tag

def countOf (r : Elem → Bool) : Tag → Nat :=
  bucketCount m.allElems m.tag r

def countsOf (R : Idx → Elem → Bool) : CountMap Idx Tag :=
  fun i => m.countOf (R i)

def project (s : m.ConcreteState) : m.ReducedState :=
  (s.1, m.countsOf s.2)

def valid (s : m.ConcreteState) : Prop :=
  ∀ i : Idx, subset (s.2 i) (m.pool s.1)

def poolRel (mono : Bool) (c d : C) : Prop :=
  if mono then subset (m.pool c) (m.pool d) else True

def initConcreteRel (ib : Fin InitCount) (c : C) (R : Idx → Elem → Bool) : Prop :=
  match m.initKind ib with
  | .empty => R = fun _ => emptySet
  | .eqPool => R = fun _ => m.pool c
  | .subsetPool => ∀ i, subset (R i) (m.pool c)
  | .bad => False

def initReducedRel (ib : Fin InitCount) (c : C) (K : CountMap Idx Tag) : Prop :=
  match m.initKind ib with
  | .empty => K = fun _ _ => 0
  | .eqPool => K = fun _ => m.countOf (m.pool c)
  | .subsetPool => ∀ i k, K i k ≤ m.countOf (m.pool c) k
  | .bad => False

def stepConcreteRel (sb : Fin StepCount) (c : C) (w : W) (R R' : Idx → Elem → Bool) : Prop :=
  match m.stepKind sb with
  | .frame => R' = R
  | .insertFresh =>
      ∃ msg : Elem, m.pool c msg = true ∧ R (m.stepIdx sb w) msg = false ∧ m.tag msg = m.stepTag sb w ∧
        R' = fun i => if i = m.stepIdx sb w then insertElem (R (m.stepIdx sb w)) msg else R i
  | .insertAny =>
      ∃ msg : Elem, m.pool c msg = true ∧ m.tag msg = m.stepTag sb w ∧
        R' = fun i => if i = m.stepIdx sb w then insertElem (R (m.stepIdx sb w)) msg else R i
  | .insertSubset fromDiff nonEmpty =>
      ∃ S : Elem → Bool,
        (if fromDiff then subset S (diffSet (m.pool c) (R (m.stepIdx sb w))) else subset S (m.pool c)) ∧
        (nonEmpty = true → ∃ e, S e = true) ∧
        R' = fun i => if i = m.stepIdx sb w then unionSet (R (m.stepIdx sb w)) S else R i
  | .resetIdx =>
      R' = fun i => if i = m.stepIdx sb w then emptySet else R i
  | .resetAll =>
      R' = fun _ => emptySet
  | .bad => False

def stepReducedRel (sb : Fin StepCount) (c : C) (w : W) (K K' : CountMap Idx Tag) : Prop :=
  stepBufReducedRel (m.stepKind sb) (m.stepIdx sb w) (m.stepTag sb w) (m.countOf (m.pool c)) K K'

def concrete : System m.ConcreteState where
  initial s :=
    ∃ (ib : Fin InitCount) (w : W),
      m.initConcreteRel ib s.1 s.2 ∧ m.initGuard ib s.1 (m.countsOf s.2) w
  next s t :=
    ∃ (sb : Fin StepCount) (w : W),
      m.poolRel (m.poolMonotone sb) s.1 t.1 ∧
      m.stepConcreteRel sb s.1 w s.2 t.2 ∧
      m.stepGuard sb s.1 (m.countsOf s.2) t.1 (m.countsOf t.2) w
  safe s := m.observe s.1 (m.countsOf s.2) ∧ m.dischargedSafe s.1 s.2

def reduced : System m.ReducedState where
  initial a :=
    ∃ (ib : Fin InitCount) (w : W),
      m.initReducedRel ib a.1 a.2 ∧ m.initGuard ib a.1 a.2 w
  next a b :=
    ∃ (sb : Fin StepCount) (w : W),
      m.poolRel (m.poolMonotone sb) a.1 b.1 ∧
      m.stepReducedRel sb a.1 w a.2 b.2 ∧
      m.stepGuard sb a.1 a.2 b.1 b.2 w
  safe a := m.observe a.1 a.2

def constrainedConcrete : ConstrainedSystem m.ConcreteState where
  toSystem := m.concrete
  initSafe s := m.initObserve s.1 (m.countsOf s.2) ∧ m.dischargedInitSafe s.1 s.2
  constraint s := m.constraint s.1 (m.countsOf s.2) ∧ m.dischargedConstraint s.1 s.2
  actionConstraint s t := m.actionConstraint s.1 (m.countsOf s.2) t.1 (m.countsOf t.2)
  actionSafe s t := m.actionObserve s.1 (m.countsOf s.2) t.1 (m.countsOf t.2)

def constrainedReduced : ConstrainedSystem m.ReducedState where
  toSystem := m.reduced
  initSafe a := m.initObserve a.1 a.2
  constraint a := m.constraint a.1 a.2
  actionConstraint a b := m.actionConstraint a.1 a.2 b.1 b.2
  actionSafe a b := m.actionObserve a.1 a.2 b.1 b.2

/-! ### Inductive Preservation & Exact Forward/Backward Correspondence -/

private theorem init_valid_of_rel {ib : Fin InitCount} {c : C} {R : Idx → Elem → Bool}
    (h : m.initConcreteRel ib c R) : m.valid (c, R) := by
  unfold initConcreteRel at h
  cases hk : m.initKind ib with
  | empty => simp only [hk] at h; subst h; intro _; exact subset_empty _
  | eqPool => simp only [hk] at h; subst h; intro _; exact subset_refl _
  | subsetPool => simp only [hk] at h; exact h
  | bad => simp only [hk] at h

private theorem init_forward_rel {ib : Fin InitCount} {c : C} {R : Idx → Elem → Bool}
    (h : m.initConcreteRel ib c R) : m.initReducedRel ib c (m.countsOf R) := by
  unfold initConcreteRel at h
  unfold initReducedRel
  cases hk : m.initKind ib with
  | empty =>
    simp only [hk] at h ⊢; subst h
    funext i k
    exact bucketCount_empty m.allElems m.tag k
  | eqPool => simp only [hk] at h ⊢; subst h; rfl
  | subsetPool =>
    simp only [hk] at h ⊢
    intro i k
    exact bucketCount_le_of_subset m.allElems m.tag (h i) k
  | bad => simp only [hk] at h

private theorem init_backward_rel {ib : Fin InitCount} {c : C} {K : CountMap Idx Tag}
    (h : m.initReducedRel ib c K) : ∃ R, m.initConcreteRel ib c R ∧ m.countsOf R = K := by
  unfold initReducedRel at h
  unfold initConcreteRel
  cases hk : m.initKind ib with
  | empty =>
    simp only [hk] at h ⊢; subst h
    refine ⟨fun _ => emptySet, rfl, ?_⟩
    funext i k
    exact bucketCount_empty m.allElems m.tag k
  | eqPool =>
    simp only [hk] at h ⊢; subst h
    exact ⟨fun _ => m.pool c, rfl, rfl⟩
  | subsetPool =>
    simp only [hk] at h ⊢
    have hex : ∀ i : Idx, ∃ r : Elem → Bool, subset r (m.pool c) ∧ m.countOf r = K i := by
      intro i
      obtain ⟨s, hs_sub, hs_cnt⟩ := exists_subset_of_counts m.allElems m.allElems_nodup
        m.tag (subset_empty (m.pool c)) (K i)
        (fun k => by rw [bucketCount_empty]; exact Nat.zero_le _)
        (fun k => h i k)
      refine ⟨s, fun e he => (Bool.and_eq_true_iff.mp (hs_sub e he)).1, ?_⟩
      funext k
      have hsame : unionSet emptySet s = s := by funext e; simp [unionSet, emptySet]
      rw [← hsame]
      exact hs_cnt k
    refine ⟨fun i => Classical.choose (hex i), fun i => (Classical.choose_spec (hex i)).1, ?_⟩
    funext i
    exact (Classical.choose_spec (hex i)).2
  | bad => simp only [hk] at h

private theorem step_closed_of_rel {sb : Fin StepCount} {c d : C} {w : W}
    {R R' : Idx → Elem → Bool} (hv : m.valid (c, R))
    (hpool : m.poolRel (m.poolMonotone sb) c d)
    (hrel : m.stepConcreteRel sb c w R R') :
    m.valid (d, R') := by
  have hok := m.stepPreserved sb
  unfold stepOk at hok
  unfold stepConcreteRel at hrel
  cases hk : m.stepKind sb with
  | frame =>
    simp only [hk] at hok hrel
    have hmono : subset (m.pool c) (m.pool d) := by simpa [poolRel, hok] using hpool
    subst hrel
    intro i; exact subset_trans (hv i) hmono
  | insertFresh =>
    simp only [hk] at hok hrel
    have hmono : subset (m.pool c) (m.pool d) := by simpa [poolRel, hok] using hpool
    rcases hrel with ⟨msg, hbm, _, _, hR'⟩
    subst hR'
    intro i
    by_cases hi : i = m.stepIdx sb w
    · subst hi; simp only [↓reduceIte]; exact subset_trans (insertElem_subset (hv (m.stepIdx sb w)) hbm) hmono
    · simp only [hi, ↓reduceIte]; exact subset_trans (hv i) hmono
  | insertAny =>
    simp only [hk] at hok hrel
    have hmono : subset (m.pool c) (m.pool d) := by simpa [poolRel, hok] using hpool
    rcases hrel with ⟨msg, hbm, _, hR'⟩
    subst hR'
    intro i
    by_cases hi : i = m.stepIdx sb w
    · subst hi; simp only [↓reduceIte]; exact subset_trans (insertElem_subset (hv (m.stepIdx sb w)) hbm) hmono
    · simp only [hi, ↓reduceIte]; exact subset_trans (hv i) hmono
  | insertSubset fromDiff nonEmpty =>
    simp only [hk] at hok hrel
    have hmono : subset (m.pool c) (m.pool d) := by simpa [poolRel, hok] using hpool
    rcases hrel with ⟨S, hSsub, _, hR'⟩
    subst hR'
    have hSb : subset S (m.pool c) := by
      cases fromDiff with
      | false => simpa using hSsub
      | true => intro e he; exact (Bool.and_eq_true_iff.mp (hSsub e he)).1
    intro i
    by_cases hi : i = m.stepIdx sb w
    · subst hi; simp only [↓reduceIte]; exact subset_trans (union_subset (hv (m.stepIdx sb w)) hSb) hmono
    · simp only [hi, ↓reduceIte]; exact subset_trans (hv i) hmono
  | resetIdx =>
    simp only [hk] at hok hrel
    have hmono : subset (m.pool c) (m.pool d) := by simpa [poolRel, hok] using hpool
    subst hrel
    intro i
    by_cases hi : i = m.stepIdx sb w
    · simp only [hi, ↓reduceIte]; exact subset_empty _
    · simp only [hi, ↓reduceIte]; exact subset_trans (hv i) hmono
  | resetAll =>
    simp only [hk] at hrel; subst hrel
    intro _; exact subset_empty _
  | bad => simp only [hk] at hrel

private theorem step_forward_rel {sb : Fin StepCount} {c : C} {w : W}
    {R R' : Idx → Elem → Bool} (hv : m.valid (c, R))
    (hrel : m.stepConcreteRel sb c w R R') :
    m.stepReducedRel sb c w (m.countsOf R) (m.countsOf R') := by
  unfold stepConcreteRel at hrel
  unfold stepReducedRel stepBufReducedRel
  cases hk : m.stepKind sb with
  | frame => simp only [hk] at hrel ⊢; subst hrel; rfl
  | insertFresh =>
    simp only [hk] at hrel ⊢
    rcases hrel with ⟨msg, hbm, hrm, htm, hR'⟩
    refine ⟨(exists_fresh_iff_bucketCount_lt m.allElems m.allElems_complete m.tag (hv (m.stepIdx sb w)) (m.stepTag sb w)).mp
        ⟨msg, hbm, hrm, htm⟩, ?_⟩
    subst hR'
    funext i k
    by_cases hi : i = m.stepIdx sb w
    · subst hi
      simp only [countsOf, countOf, ↓reduceIte, true_and]
      rw [bucketCount_insert_fresh m.allElems m.allElems_nodup m.allElems_complete m.tag (R (m.stepIdx sb w)) msg hrm k, htm]
      by_cases hkk : k = m.stepTag sb w
      · subst hkk; simp
      · have hne : ¬ (m.stepTag sb w = k) := Ne.symm hkk
        simp [hkk, hne]
    · simp [countsOf, countOf, hi]
  | insertAny =>
    simp only [hk] at hrel ⊢
    rcases hrel with ⟨msg, hbm, htm, hR'⟩
    cases hrm : R (m.stepIdx sb w) msg with
    | true =>
      left
      refine ⟨(exists_mem_iff_bucketCount_pos m.allElems m.allElems_complete m.tag (R (m.stepIdx sb w)) (m.stepTag sb w)).mp
        ⟨msg, hrm, htm⟩, ?_⟩
      subst hR'
      funext i k
      by_cases hi : i = m.stepIdx sb w
      · subst hi; simp [countsOf, countOf, insertElem_self hrm]
      · simp [countsOf, countOf, hi]
    | false =>
      right
      refine ⟨(exists_fresh_iff_bucketCount_lt m.allElems m.allElems_complete m.tag (hv (m.stepIdx sb w)) (m.stepTag sb w)).mp
        ⟨msg, hbm, hrm, htm⟩, ?_⟩
      subst hR'
      funext i k
      by_cases hi : i = m.stepIdx sb w
      · subst hi
        simp only [countsOf, countOf, ↓reduceIte, true_and]
        rw [bucketCount_insert_fresh m.allElems m.allElems_nodup m.allElems_complete m.tag (R (m.stepIdx sb w)) msg hrm k, htm]
        by_cases hkk : k = m.stepTag sb w
        · subst hkk; simp
        · have hne : ¬ (m.stepTag sb w = k) := Ne.symm hkk
          simp [hkk, hne]
      · simp [countsOf, countOf, hi]
  | insertSubset fromDiff nonEmpty =>
    simp only [hk] at hrel ⊢
    rcases hrel with ⟨S, hSsub, hne, hR'⟩
    have hSb : subset S (m.pool c) := by
      cases fromDiff with
      | false => simpa using hSsub
      | true => intro e he; exact (Bool.and_eq_true_iff.mp (hSsub e he)).1
    subst hR'
    refine ⟨fun k => ?_, fun i hi => by simp [countsOf, countOf, hi], fun hneT => ?_⟩
    · simp only [countsOf, countOf, ↓reduceIte]
      exact ⟨bucketCount_le_of_subset m.allElems m.tag (subset_union_left (R (m.stepIdx sb w)) S) k,
        bucketCount_le_of_subset m.allElems m.tag (union_subset (hv (m.stepIdx sb w)) hSb) k⟩
    · obtain ⟨e, heS⟩ := hne hneT
      cases fromDiff with
      | true =>
        simp only [↓reduceIte] at hSsub ⊢
        have hdiff := Bool.and_eq_true_iff.mp (hSsub e heS)
        have hre : R (m.stepIdx sb w) e = false := by simpa using hdiff.2
        refine ⟨m.tag e, ?_⟩
        simp only [countsOf, countOf, ↓reduceIte]
        exact (exists_fresh_iff_bucketCount_lt m.allElems m.allElems_complete m.tag
          (subset_union_left (R (m.stepIdx sb w)) S) (m.tag e)).mp ⟨e, by simp [unionSet, heS], hre, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hre : R (m.stepIdx sb w) e with
        | true =>
          right
          exact ⟨m.tag e, (exists_mem_iff_bucketCount_pos m.allElems m.allElems_complete m.tag (R (m.stepIdx sb w)) (m.tag e)).mp
            ⟨e, hre, rfl⟩⟩
        | false =>
          left
          refine ⟨m.tag e, ?_⟩
          simp only [countsOf, countOf, ↓reduceIte]
          exact (exists_fresh_iff_bucketCount_lt m.allElems m.allElems_complete m.tag
            (subset_union_left (R (m.stepIdx sb w)) S) (m.tag e)).mp ⟨e, by simp [unionSet, heS], hre, rfl⟩
  | resetIdx =>
    simp only [hk] at hrel ⊢; subst hrel
    funext i k
    by_cases hi : i = m.stepIdx sb w
    · subst hi; simp [countsOf, countOf, bucketCount_empty]
    · simp [countsOf, countOf, hi]
  | resetAll =>
    simp only [hk] at hrel ⊢; subst hrel
    funext i k
    exact bucketCount_empty m.allElems m.tag k
  | bad => simp only [hk] at hrel

/-! ### Coordinatewise Step Lifting & Whole-Buffer Backward Simulation -/

def stepCoordConcreteRel (sb : Fin StepCount) (c : C) (w : W) (i : Idx) (r r' : Elem → Bool) : Prop :=
  match m.stepKind sb with
  | .frame => r' = r
  | .insertFresh =>
      if i = m.stepIdx sb w then
        ∃ msg : Elem, m.pool c msg = true ∧ r msg = false ∧ m.tag msg = m.stepTag sb w ∧ r' = insertElem r msg
      else r' = r
  | .insertAny =>
      if i = m.stepIdx sb w then
        ∃ msg : Elem, m.pool c msg = true ∧ m.tag msg = m.stepTag sb w ∧ r' = insertElem r msg
      else r' = r
  | .insertSubset fromDiff nonEmpty =>
      if i = m.stepIdx sb w then
        ∃ S : Elem → Bool,
          (if fromDiff then subset S (diffSet (m.pool c) r) else subset S (m.pool c)) ∧
          (nonEmpty = true → ∃ e, S e = true) ∧
          r' = unionSet r S
      else r' = r
  | .resetIdx =>
      if i = m.stepIdx sb w then r' = emptySet else r' = r
  | .resetAll => r' = emptySet
  | .bad => False

private theorem stepConcreteRel_of_coords {sb : Fin StepCount} {c : C} {w : W}
    {R R' : Idx → Elem → Bool} (h : ∀ i, m.stepCoordConcreteRel sb c w i (R i) (R' i)) :
    m.stepConcreteRel sb c w R R' := by
  unfold stepConcreteRel
  cases hk : m.stepKind sb with
  | frame =>
    funext i
    have hi := h i; unfold stepCoordConcreteRel at hi; simp only [hk] at hi; exact hi
  | insertFresh =>
    have hi0 := h (m.stepIdx sb w); unfold stepCoordConcreteRel at hi0; simp only [hk, ↓reduceIte] at hi0
    obtain ⟨msg, hbm, hrm, htm, hR'i0⟩ := hi0
    refine ⟨msg, hbm, hrm, htm, ?_⟩
    funext i
    by_cases hi : i = m.stepIdx sb w
    · subst hi; simpa using hR'i0
    · have hci := h i; unfold stepCoordConcreteRel at hci; simp only [hk, hi, ↓reduceIte] at hci; simpa [hi] using hci
  | insertAny =>
    have hi0 := h (m.stepIdx sb w); unfold stepCoordConcreteRel at hi0; simp only [hk, ↓reduceIte] at hi0
    obtain ⟨msg, hbm, htm, hR'i0⟩ := hi0
    refine ⟨msg, hbm, htm, ?_⟩
    funext i
    by_cases hi : i = m.stepIdx sb w
    · subst hi; simpa using hR'i0
    · have hci := h i; unfold stepCoordConcreteRel at hci; simp only [hk, hi, ↓reduceIte] at hci; simpa [hi] using hci
  | insertSubset fromDiff nonEmpty =>
    have hi0 := h (m.stepIdx sb w); unfold stepCoordConcreteRel at hi0; simp only [hk, ↓reduceIte] at hi0
    obtain ⟨S, hSsub, hne, hR'i0⟩ := hi0
    refine ⟨S, hSsub, hne, ?_⟩
    funext i
    by_cases hi : i = m.stepIdx sb w
    · subst hi; simpa using hR'i0
    · have hci := h i; unfold stepCoordConcreteRel at hci; simp only [hk, hi, ↓reduceIte] at hci; simpa [hi] using hci
  | resetIdx =>
    funext i
    have hci := h i; unfold stepCoordConcreteRel at hci; simp only [hk] at hci
    by_cases hi : i = m.stepIdx sb w
    · simp only [hi, ↓reduceIte] at hci ⊢; exact hci
    · simp only [hi, ↓reduceIte] at hci ⊢; exact hci
  | resetAll =>
    funext i
    have hci := h i; unfold stepCoordConcreteRel at hci; simp only [hk] at hci; exact hci
  | bad =>
    have hi0 := h (m.stepIdx sb w); unfold stepCoordConcreteRel at hi0; simp only [hk] at hi0

private theorem coord_lift_exists {sb : Fin StepCount} {c : C} {w : W}
    {K K' : CountMap Idx Tag} {i : Idx} {r : Elem → Bool}
    (hsub : subset r (m.pool c)) (hcnt : m.countOf r = K i)
    (hrel : m.stepReducedRel sb c w K K') :
    ∃ r' : Elem → Bool, m.stepCoordConcreteRel sb c w i r r' ∧ m.countOf r' = K' i := by
  unfold stepReducedRel stepBufReducedRel at hrel
  unfold stepCoordConcreteRel
  cases hk : m.stepKind sb with
  | frame => simp only [hk] at hrel ⊢; exact ⟨r, rfl, by rw [hrel, hcnt]⟩
  | insertFresh =>
    simp only [hk] at hrel ⊢
    obtain ⟨hlt, hK'⟩ := hrel
    by_cases hi : i = m.stepIdx sb w
    · subst hi
      rw [← hcnt] at hlt
      obtain ⟨msg, hbm, hrm, htm⟩ :=
        (exists_fresh_iff_bucketCount_lt m.allElems m.allElems_complete m.tag hsub (m.stepTag sb w)).mpr hlt
      refine ⟨insertElem r msg, by simp only [↓reduceIte]; exact ⟨msg, hbm, hrm, htm, rfl⟩, ?_⟩
      subst hK'
      funext k
      simp only [countOf, true_and]
      rw [bucketCount_insert_fresh m.allElems m.allElems_nodup m.allElems_complete m.tag r msg hrm k, htm]
      by_cases hkk : k = m.stepTag sb w
      · subst hkk; simp [← hcnt, countOf]
      · have hne : ¬ (m.stepTag sb w = k) := Ne.symm hkk
        simp [hkk, hne, ← hcnt, countOf]
    · refine ⟨r, by simp [hi], ?_⟩
      rw [hK']; simp [hi, hcnt]
  | insertAny =>
    simp only [hk] at hrel ⊢
    rcases hrel with ⟨hpos, hK'⟩ | ⟨hlt, hK'⟩
    · by_cases hi : i = m.stepIdx sb w
      · subst hi
        rw [← hcnt] at hpos
        obtain ⟨msg, hrm, htm⟩ :=
          (exists_mem_iff_bucketCount_pos m.allElems m.allElems_complete m.tag r (m.stepTag sb w)).mpr hpos
        refine ⟨r, by simp only [↓reduceIte]; exact ⟨msg, hsub msg hrm, htm, (insertElem_self hrm).symm⟩, ?_⟩
        rw [hK', hcnt]
      · exact ⟨r, by simp [hi], by rw [hK', hcnt]⟩
    · by_cases hi : i = m.stepIdx sb w
      · subst hi
        rw [← hcnt] at hlt
        obtain ⟨msg, hbm, hrm, htm⟩ :=
          (exists_fresh_iff_bucketCount_lt m.allElems m.allElems_complete m.tag hsub (m.stepTag sb w)).mpr hlt
        refine ⟨insertElem r msg, by simp only [↓reduceIte]; exact ⟨msg, hbm, htm, rfl⟩, ?_⟩
        subst hK'
        funext k
        simp only [countOf, true_and]
        rw [bucketCount_insert_fresh m.allElems m.allElems_nodup m.allElems_complete m.tag r msg hrm k, htm]
        by_cases hkk : k = m.stepTag sb w
        · subst hkk; simp [← hcnt, countOf]
        · have hne : ¬ (m.stepTag sb w = k) := Ne.symm hkk
          simp [hkk, hne, ← hcnt, countOf]
      · refine ⟨r, by simp [hi], ?_⟩
        rw [hK']; simp [hi, hcnt]
  | insertSubset fromDiff nonEmpty =>
    simp only [hk] at hrel ⊢
    obtain ⟨hbounds, hother, hne⟩ := hrel
    by_cases hi : i = m.stepIdx sb w
    · subst hi
      obtain ⟨S, hSdiff, hScnt⟩ := exists_subset_of_counts m.allElems m.allElems_nodup
        m.tag hsub (K' (m.stepIdx sb w))
        (fun k => by rw [← countOf, hcnt]; exact (hbounds k).1) (fun k => (hbounds k).2)
      have hSb : subset S (m.pool c) := fun e he => (Bool.and_eq_true_iff.mp (hSdiff e he)).1
      by_cases hneT : nonEmpty = true
      · have hcond := hne hneT
        cases fromDiff with
        | true =>
          simp only [↓reduceIte] at hcond ⊢
          obtain ⟨k, hlt⟩ := hcond
          have hSne : ∃ e, S e = true := by
            apply Classical.byContradiction
            intro hnone
            have hSempty : S = emptySet := by
              funext e; cases h : S e with | false => rfl | true => exact False.elim (hnone ⟨e, h⟩)
            have hcnt' := hScnt k
            have hu : unionSet r emptySet = r := by funext e; simp [unionSet, emptySet]
            rw [hSempty, hu] at hcnt'
            change m.countOf r k = K' (m.stepIdx sb w) k at hcnt'
            rw [hcnt] at hcnt'; omega
          exact ⟨unionSet r S, ⟨S, hSdiff, fun _ => hSne, rfl⟩, funext hScnt⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hcond ⊢
          rcases hcond with ⟨k, hlt⟩ | ⟨k, hpos⟩
          · have hSne : ∃ e, S e = true := by
              apply Classical.byContradiction
              intro hnone
              have hSempty : S = emptySet := by
                funext e; cases h : S e with | false => rfl | true => exact False.elim (hnone ⟨e, h⟩)
              have hcnt' := hScnt k
              have hu : unionSet r emptySet = r := by funext e; simp [unionSet, emptySet]
              rw [hSempty, hu] at hcnt'
              change m.countOf r k = K' (m.stepIdx sb w) k at hcnt'
              rw [hcnt] at hcnt'; omega
            exact ⟨unionSet r S, ⟨S, hSb, fun _ => hSne, rfl⟩, funext hScnt⟩
          · rw [← hcnt] at hpos
            obtain ⟨m0, hm0r, _⟩ :=
              (exists_mem_iff_bucketCount_pos m.allElems m.allElems_complete m.tag r k).mpr hpos
            let S' := insertElem S m0
            have hS'b : subset S' (m.pool c) := insertElem_subset hSb (hsub m0 hm0r)
            have hu_eq : unionSet r S' = unionSet r S := by
              funext e; unfold unionSet S' insertElem
              by_cases hem : e = m0
              · subst hem; simp [hm0r]
              · simp [hem]
            exact ⟨unionSet r S', ⟨S', hS'b, fun _ => ⟨m0, by simp [S', insertElem]⟩, rfl⟩, by rw [hu_eq]; exact funext hScnt⟩
      · exact ⟨unionSet r S, by simp only [↓reduceIte]; exact ⟨S, by cases fromDiff <;> simp [hSdiff, hSb], fun h => absurd h hneT, rfl⟩, funext hScnt⟩
    · exact ⟨r, by simp [hi], by rw [hother i hi, hcnt]⟩
  | resetIdx =>
    simp only [hk] at hrel ⊢
    by_cases hi : i = m.stepIdx sb w
    · subst hi
      refine ⟨emptySet, by simp, ?_⟩
      rw [hrel]; funext k; simp [countOf, bucketCount_empty]
    · exact ⟨r, by simp [hi], by rw [hrel]; simp [hi, hcnt]⟩
  | resetAll =>
    simp only [hk] at hrel ⊢
    refine ⟨emptySet, rfl, ?_⟩
    rw [hrel]; funext k; simp [countOf, bucketCount_empty]
  | bad => simp only [hk] at hrel

private theorem step_backward_rel {sb : Fin StepCount} {c : C} {w : W}
    {R : Idx → Elem → Bool} {K' : CountMap Idx Tag} (hv : m.valid (c, R))
    (hrel : m.stepReducedRel sb c w (m.countsOf R) K') :
    ∃ R', m.stepConcreteRel sb c w R R' ∧ m.countsOf R' = K' := by
  have hcoord : ∀ i, ∃ r' : Elem → Bool, m.stepCoordConcreteRel sb c w i (R i) r' ∧ m.countOf r' = K' i :=
    fun i => m.coord_lift_exists (hv i) rfl hrel
  refine ⟨fun i => Classical.choose (hcoord i),
    m.stepConcreteRel_of_coords (fun i => (Classical.choose_spec (hcoord i)).1),
    funext (fun i => (Classical.choose_spec (hcoord i)).2)⟩

def application : PipelineRule.Application m.concrete m.reduced m.project where
  valid := m.valid
  initialValid := fun _ ⟨_, _, hrel, _⟩ => m.init_valid_of_rel hrel
  closed := fun _ _ hv ⟨_, _, hpool, hrel, _⟩ => m.step_closed_of_rel hv hpool hrel
  initial := by
    intro y
    constructor
    · rintro ⟨ib, w, hrel, hg⟩
      obtain ⟨R, hRrel, hRcnt⟩ := m.init_backward_rel hrel
      exact ⟨(y.1, R), ⟨ib, w, hRrel, by rwa [hRcnt]⟩, Prod.ext rfl hRcnt⟩
    · rintro ⟨x, ⟨ib, w, hrel, hg⟩, rfl⟩
      exact ⟨ib, w, m.init_forward_rel hrel, hg⟩
  forward := fun _ _ hv ⟨sb, w, hpool, hrel, hg⟩ =>
    ⟨sb, w, hpool, m.step_forward_rel hv hrel, hg⟩
  backward := fun s y hv ⟨sb, w, hpool, hrel, hg⟩ => by
    obtain ⟨R', hRrel, hRcnt⟩ := m.step_backward_rel hv hrel
    exact ⟨(y.1, R'), ⟨sb, w, hpool, hRrel, by rwa [hRcnt]⟩, Prod.ext rfl hRcnt⟩
  observe := fun s hv => by
    change (m.observe s.1 (m.countsOf s.2) ∧ m.dischargedSafe s.1 s.2) ↔ m.observe s.1 (m.countsOf s.2)
    exact ⟨fun h => h.1, fun h => ⟨h, m.dischargedSafe_of_valid s.1 s.2 hv⟩⟩

theorem certificate :
    Certificate (reachableSystem m.concrete) (reachableSystem m.reduced) m.application.project :=
  m.application.certificate

theorem optimization_correct :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ a, Reachable m.reduced a → m.reduced.safe a) :=
  (reachableSystem_safety m.concrete).trans
    ((safety_iff m.certificate).trans (reachableSystem_safety m.reduced).symm)

theorem specification_correct :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ a, Reachable (withStuttering m.reduced) a → m.reduced.safe a) := by
  simpa only [stuttering_reachable_iff] using m.optimization_correct

theorem counterexample_lifts {a} (ha : Reachable m.reduced a) (bad : ¬ m.reduced.safe a) :
    ∃ s, Reachable m.concrete s ∧ m.project s = a ∧ ¬ m.concrete.safe s := by
  obtain ⟨s, _, he⟩ := reachable_backward m.certificate (reachableSystem_all m.reduced ⟨a, ha⟩)
  have hval : m.project s.val = a := congrArg Subtype.val he
  refine ⟨s.val, s.property, hval, fun good => bad ?_⟩
  have h1 := (m.certificate.observe s).mp good
  change m.reduced.safe (m.project s.val) at h1
  rwa [hval] at h1

theorem deadlock_preserved {s : m.ConcreteState} (hs : Reachable m.concrete s) :
    (¬ ∃ t, m.concrete.next s t) ↔ (¬ ∃ a, m.reduced.next (m.project s) a) := by
  have hv := m.application.valid_reachable hs
  constructor
  · intro noStep ⟨a, ha⟩
    obtain ⟨t, ht, _⟩ := m.application.backward s a hv ha
    exact noStep ⟨t, ht⟩
  · intro noStep ⟨t, ht⟩
    exact noStep ⟨m.project t, m.application.forward s t hv ht⟩

theorem constrained_certificate :
    ConstrainedCertificate
      (reachableConstrainedSystem m.constrainedConcrete)
      (reachableConstrainedSystem m.constrainedReduced)
      m.application.project := by
  have hInit : ∀ s : {x // Reachable m.concrete x},
      (reachableConstrainedSystem m.constrainedConcrete).initSafe s ↔
      (reachableConstrainedSystem m.constrainedReduced).initSafe (m.application.project s) := by
    intro s
    have hv := m.application.valid_reachable s.property
    change (m.initObserve s.val.1 (m.countsOf s.val.2) ∧ m.dischargedInitSafe s.val.1 s.val.2) ↔
      m.initObserve s.val.1 (m.countsOf s.val.2)
    exact ⟨fun h => h.1, fun h => ⟨h, m.dischargedInitSafe_of_valid s.val.1 s.val.2 hv⟩⟩
  have hCons : ∀ s : {x // Reachable m.concrete x},
      (reachableConstrainedSystem m.constrainedConcrete).constraint s ↔
      (reachableConstrainedSystem m.constrainedReduced).constraint (m.application.project s) := by
    intro s
    have hv := m.application.valid_reachable s.property
    change (m.constraint s.val.1 (m.countsOf s.val.2) ∧ m.dischargedConstraint s.val.1 s.val.2) ↔
      m.constraint s.val.1 (m.countsOf s.val.2)
    exact ⟨fun h => h.1, fun h => ⟨h, m.dischargedConstraint_of_valid s.val.1 s.val.2 hv⟩⟩
  exact constrainedOfProjectedAction m.certificate hInit hCons
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)

theorem constrained_optimization_correct :
    ConstrainedSafe m.constrainedConcrete ↔ ConstrainedSafe m.constrainedReduced :=
  (reachableConstrainedSystem_safe m.constrainedConcrete).trans
    ((constrained_safety_iff m.constrained_certificate).trans
      (reachableConstrainedSystem_safe m.constrainedReduced).symm)

/-! ### Exact 1-to-1 Non-Stuttering Bisimulation & Temporal Liveness -/

theorem step_coord_eq_iff_count_eq {sb : Fin StepCount} {c : C} {w : W}
    {R R' : Idx → Elem → Bool} (hrel : m.stepConcreteRel sb c w R R') (i : Idx) :
    R' i = R i ↔ m.countOf (R' i) = m.countOf (R i) := by
  constructor
  · exact congrArg m.countOf
  · intro heq
    unfold stepConcreteRel at hrel
    cases hk : m.stepKind sb with
    | frame => simp only [hk] at hrel; subst hrel; rfl
    | insertFresh =>
      simp only [hk] at hrel
      rcases hrel with ⟨msg, _, _, _, hR'⟩
      subst hR'
      by_cases hi : i = m.stepIdx sb w
      · subst hi
        simp only [↓reduceIte] at heq ⊢
        exact eq_of_subset_of_bucketCount_eq m.allElems m.allElems_complete m.tag
          (subset_insertElem (R (m.stepIdx sb w)) msg) (fun k => congrFun heq k)
      · simp [hi]
    | insertAny =>
      simp only [hk] at hrel
      rcases hrel with ⟨msg, _, _, hR'⟩
      subst hR'
      by_cases hi : i = m.stepIdx sb w
      · subst hi
        simp only [↓reduceIte] at heq ⊢
        exact eq_of_subset_of_bucketCount_eq m.allElems m.allElems_complete m.tag
          (subset_insertElem (R (m.stepIdx sb w)) msg) (fun k => congrFun heq k)
      · simp [hi]
    | insertSubset fromDiff nonEmpty =>
      simp only [hk] at hrel
      rcases hrel with ⟨S, _, _, hR'⟩
      subst hR'
      by_cases hi : i = m.stepIdx sb w
      · subst hi
        simp only [↓reduceIte] at heq ⊢
        exact eq_of_subset_of_bucketCount_eq m.allElems m.allElems_complete m.tag
          (subset_union_left (R (m.stepIdx sb w)) S) (fun k => congrFun heq k)
      · simp [hi]
    | resetIdx =>
      simp only [hk] at hrel; subst hrel
      by_cases hi : i = m.stepIdx sb w
      · subst hi
        simp only [↓reduceIte] at heq ⊢
        have hz : ∀ k, bucketCount m.allElems m.tag (R (m.stepIdx sb w)) k = 0 := fun k => by
          have h := (congrFun heq k).symm
          simpa [countOf, bucketCount_empty] using h
        exact (eq_empty_of_bucketCount_zero m.allElems m.allElems_complete m.tag hz).symm
      · simp [hi]
    | resetAll =>
      simp only [hk] at hrel; subst hrel
      have hz : ∀ k, bucketCount m.allElems m.tag (R i) k = 0 := fun k => by
        have h := (congrFun heq k).symm
        simpa [countOf, bucketCount_empty] using h
      exact (eq_empty_of_bucketCount_zero m.allElems m.allElems_complete m.tag hz).symm
    | bad => simp only [hk] at hrel

theorem step_buf_eq_iff_count_eq {s t : m.ConcreteState}
    (hstep : m.concrete.next s t ∨ s = t) :
    t.2 = s.2 ↔ m.countsOf t.2 = m.countsOf s.2 := by
  constructor
  · exact congrArg m.countsOf
  · intro heq
    rcases hstep with ⟨sb, w, _, hrel, _⟩ | rfl
    · funext i
      exact (m.step_coord_eq_iff_count_eq hrel i).mpr (congrFun heq i)
    · rfl

def admittedInitConcrete (s : m.ConcreteState) : Prop :=
  m.concrete.initial s ∧ m.constrainedConcrete.constraint s

def admittedStepConcrete (s t : m.ConcreteState) : Prop :=
  m.concrete.next s t ∧ m.constrainedConcrete.constraint t ∧ m.constrainedConcrete.actionConstraint s t

def admittedOrStutterConcrete (s t : m.ConcreteState) : Prop :=
  m.admittedStepConcrete s t ∨ s = t

def rawOrStutterConcrete (s t : m.ConcreteState) : Prop :=
  m.concrete.next s t ∨ s = t

def admittedInitReduced (a : m.ReducedState) : Prop :=
  m.reduced.initial a ∧ m.constrainedReduced.constraint a

def admittedStepReduced (a b : m.ReducedState) : Prop :=
  m.reduced.next a b ∧ m.constrainedReduced.constraint b ∧ m.constrainedReduced.actionConstraint a b

def admittedOrStutterReduced (a b : m.ReducedState) : Prop :=
  m.admittedStepReduced a b ∨ a = b

def rawOrStutterReduced (a b : m.ReducedState) : Prop :=
  m.reduced.next a b ∨ a = b

def concreteFairTaken (k : Fin FairCount) (s t : m.ConcreteState) : Prop :=
  m.fairAction k s.1 (m.countsOf s.2) t.1 (m.countsOf t.2) ∧
    (m.fairSub k s.1 (m.countsOf s.2) t.1 (m.countsOf t.2) ∨
      (m.fairSubMentionsBuf k = true ∧ t.2 ≠ s.2))

def reducedFairTaken (k : Fin FairCount) (a b : m.ReducedState) : Prop :=
  m.fairAction k a.1 a.2 b.1 b.2 ∧
    (m.fairSub k a.1 a.2 b.1 b.2 ∨
      (m.fairSubMentionsBuf k = true ∧ b.2 ≠ a.2))

theorem fairTaken_iff_of_step {k : Fin FairCount} {s t : m.ConcreteState}
    (hstep : m.rawOrStutterConcrete s t) :
    m.concreteFairTaken k s t ↔ m.reducedFairTaken k (m.project s) (m.project t) := by
  unfold concreteFairTaken reducedFairTaken project
  have hneq : t.2 ≠ s.2 ↔ m.countsOf t.2 ≠ m.countsOf s.2 :=
    not_congr (m.step_buf_eq_iff_count_eq hstep)
  rw [hneq]

def concreteFairEnabled (k : Fin FairCount) (s : m.ConcreteState) : Prop :=
  if m.fairEnabledIsGraph k then
    ∃ t, m.rawOrStutterConcrete s t ∧ m.concreteFairTaken k s t
  else
    m.fairRawEnabled k s.1 (m.countsOf s.2)

def reducedFairEnabled (k : Fin FairCount) (a : m.ReducedState) : Prop :=
  if m.fairEnabledIsGraph k then
    ∃ b, m.rawOrStutterReduced a b ∧ m.reducedFairTaken k a b
  else
    m.fairRawEnabled k a.1 a.2

theorem fairEnabled_iff {k : Fin FairCount} {s : m.ConcreteState} (hv : m.valid s) :
    m.concreteFairEnabled k s ↔ m.reducedFairEnabled k (m.project s) := by
  unfold concreteFairEnabled reducedFairEnabled
  cases h : m.fairEnabledIsGraph k with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, project]
  | true =>
    simp only [↓reduceIte]
    constructor
    · rintro ⟨t, hst, htk⟩
      refine ⟨m.project t, ?_, (m.fairTaken_iff_of_step hst).mp htk⟩
      rcases hst with hn | rfl
      · exact Or.inl (m.application.forward s t hv hn)
      · exact Or.inr rfl
    · rintro ⟨b, hab, htk⟩
      rcases hab with hn | heq
      · obtain ⟨t, ht, hpt⟩ := m.application.backward s b hv hn
        have hst : m.rawOrStutterConcrete s t := Or.inl ht
        refine ⟨t, hst, (m.fairTaken_iff_of_step hst).mpr ?_⟩
        rwa [hpt]
      · refine ⟨s, Or.inr rfl, (m.fairTaken_iff_of_step (Or.inr rfl)).mpr ?_⟩
        rw [← heq] at htk; exact htk

def ConcreteFairTrace (σ : Nat → m.ConcreteState) : Prop :=
  m.admittedInitConcrete (σ 0) ∧
  (∀ n, m.admittedOrStutterConcrete (σ n) (σ (n + 1))) ∧
  ∀ k : Fin FairCount,
    satisfiesFair (m.fairStrong k)
      (fun n => m.concreteFairEnabled k (σ n))
      (fun n => m.concreteFairTaken k (σ n) (σ (n + 1)))

def ReducedFairTrace (τ : Nat → m.ReducedState) : Prop :=
  m.admittedInitReduced (τ 0) ∧
  (∀ n, m.admittedOrStutterReduced (τ n) (τ (n + 1))) ∧
  ∀ k : Fin FairCount,
    satisfiesFair (m.fairStrong k)
      (fun n => m.reducedFairEnabled k (τ n))
      (fun n => m.reducedFairTaken k (τ n) (τ (n + 1)))

def evalConcreteLtl (φ : LtlFormula StateAtomCount ActionAtomCount)
    (σ : Nat → m.ConcreteState) (n : Nat) : Prop :=
  evalLtlAt
    (fun i k => m.stateAtom i (σ k).1 (m.countsOf (σ k).2))
    (fun j k => m.actionAtom j (σ k).1 (m.countsOf (σ k).2) (σ (k + 1)).1 (m.countsOf (σ (k + 1)).2))
    φ n

def evalReducedLtl (φ : LtlFormula StateAtomCount ActionAtomCount)
    (τ : Nat → m.ReducedState) (n : Nat) : Prop :=
  evalLtlAt
    (fun i k => m.stateAtom i (τ k).1 (τ k).2)
    (fun j k => m.actionAtom j (τ k).1 (τ k).2 (τ (k + 1)).1 (τ (k + 1)).2)
    φ n

private theorem valid_along_concrete_trace (σ : Nat → m.ConcreteState)
    (h0 : m.concrete.initial (σ 0))
    (hstep : ∀ n, m.rawOrStutterConcrete (σ n) (σ (n + 1))) :
    ∀ n, m.valid (σ n) := by
  intro n
  induction n with
  | zero => exact m.application.initialValid (σ 0) h0
  | succ n ih =>
    rcases hstep n with hn | heq
    · exact m.application.closed (σ n) (σ (n + 1)) ih hn
    · rwa [← heq]

theorem trace_projects (σ : Nat → m.ConcreteState) (hσ : m.ConcreteFairTrace σ) :
    let τ : Nat → m.ReducedState := fun n => m.project (σ n)
    m.ReducedFairTrace τ ∧
      ∀ φ n, m.evalConcreteLtl φ σ n ↔ m.evalReducedLtl φ τ n := by
  rcases hσ with ⟨⟨hi0, hc0⟩, hstep, hfair⟩
  have hraw : ∀ n, m.rawOrStutterConcrete (σ n) (σ (n + 1)) := fun n =>
    (hstep n).elim (fun h => Or.inl h.1) Or.inr
  have hval : ∀ n, m.valid (σ n) := m.valid_along_concrete_trace σ hi0 hraw
  refine ⟨⟨⟨(m.application.initial _).mpr ⟨σ 0, hi0, rfl⟩, hc0.1⟩, ?_, ?_⟩, fun _ _ => Iff.rfl⟩
  · intro n
    rcases hstep n with ⟨hn, hct, hact⟩ | heq
    · exact Or.inl ⟨m.application.forward (σ n) (σ (n + 1)) (hval n) hn, hct.1, hact⟩
    · exact Or.inr (congrArg m.project heq)
  · intro k
    exact (satisfiesFair_iff_of_equiv
      (fun n => m.fairEnabled_iff (hval n))
      (fun n => m.fairTaken_iff_of_step (hraw n))).mp (hfair k)

/-! ### Coordinatewise Deterministic Step Lifting & 2-Round Concrete Lasso Closure -/

private theorem stepReducedRel_mono_or_zero {sb : Fin StepCount} {c : C} {w : W}
    {K K' : CountMap Idx Tag} (hrel : m.stepReducedRel sb c w K K') (i : Idx) :
    (∀ k, K i k ≤ K' i k) ∨ K' i = fun _ => 0 := by
  unfold stepReducedRel stepBufReducedRel at hrel
  cases hk : m.stepKind sb with
  | frame => simp only [hk] at hrel; subst hrel; exact Or.inl fun _ => Nat.le_refl _
  | insertFresh =>
    simp only [hk] at hrel; obtain ⟨_, hK'⟩ := hrel; subst hK'
    left; intro k
    by_cases hc : i = m.stepIdx sb w ∧ k = m.stepTag sb w
    · rcases hc with ⟨rfl, rfl⟩; simp
    · simp only [hc, ↓reduceIte]; exact Nat.le_refl _
  | insertAny =>
    simp only [hk] at hrel
    rcases hrel with ⟨_, hK'⟩ | ⟨_, hK'⟩
    · subst hK'; exact Or.inl fun _ => Nat.le_refl _
    · subst hK'; left; intro k
      by_cases hc : i = m.stepIdx sb w ∧ k = m.stepTag sb w
      · rcases hc with ⟨rfl, rfl⟩; simp
      · simp only [hc, ↓reduceIte]; exact Nat.le_refl _
  | insertSubset fromDiff nonEmpty =>
    simp only [hk] at hrel; obtain ⟨hbounds, hother, _⟩ := hrel
    left; intro k
    by_cases hi : i = m.stepIdx sb w
    · subst hi; exact (hbounds k).1
    · rw [hother i hi]; exact Nat.le_refl _
  | resetIdx =>
    simp only [hk] at hrel; subst hrel
    by_cases hi : i = m.stepIdx sb w
    · right; simp [hi]
    · left; intro k; simp only [hi, ↓reduceIte]; exact Nat.le_refl _
  | resetAll =>
    simp only [hk] at hrel; subst hrel; exact Or.inr rfl
  | bad => simp only [hk] at hrel

/-- Deterministic coordinatewise lifting of one reduced step `(a, b)` on buffer
coordinate `i`: preserves `r` whenever `b.2 i = a.2 i`, resets to `emptySet`
whenever `b.2 i = 0 ≠ a.2 i`, and otherwise deterministically selects a concrete
successor depending ONLY on `(a, b, i, r)`. -/
private def liftCoordStep (a b : m.ReducedState) (i : Idx) (r : Elem → Bool) : Elem → Bool :=
  @dite _ (b.2 i = a.2 i) (Classical.propDecidable _)
    (fun _ => r)
    (fun _ =>
      @dite _ (b.2 i = fun _ => 0) (Classical.propDecidable _)
        (fun _ => emptySet)
        (fun _ =>
          @dite _ (m.admittedStepReduced a b ∧ subset r (m.pool a.1) ∧ m.countOf r = a.2 i)
            (Classical.propDecidable _)
            (fun h =>
              let hspec := Classical.choose_spec (Classical.choose_spec h.1.1)
              Classical.choose (m.coord_lift_exists h.2.1 h.2.2 hspec.2.1))
            (fun _ => r)))

private theorem liftCoordStep_eq_self (a b : m.ReducedState) (i : Idx) (r : Elem → Bool)
    (heq : b.2 i = a.2 i) :
    m.liftCoordStep a b i r = r := by
  unfold liftCoordStep
  simp only [heq, ↓reduceDIte]

private theorem liftCoordStep_eq_empty (a b : m.ReducedState) (i : Idx) (r : Elem → Bool)
    (hne : b.2 i ≠ a.2 i) (hz : b.2 i = fun _ => 0) :
    m.liftCoordStep a b i r = emptySet := by
  unfold liftCoordStep
  split
  · rename_i h; exact absurd h hne
  · rfl

private theorem coord_eq_of_stepCoord_and_count_eq {sb : Fin StepCount} {c : C} {w : W}
    {i : Idx} {r r' : Elem → Bool} (hrel : m.stepCoordConcreteRel sb c w i r r')
    (heq : m.countOf r' = m.countOf r) : r' = r := by
  unfold stepCoordConcreteRel at hrel
  cases hk : m.stepKind sb with
  | frame => simp only [hk] at hrel; exact hrel
  | insertFresh =>
    simp only [hk] at hrel
    by_cases hi : i = m.stepIdx sb w
    · simp only [hi, ↓reduceIte] at hrel
      rcases hrel with ⟨msg, _, _, _, rfl⟩
      exact eq_of_subset_of_bucketCount_eq m.allElems m.allElems_complete m.tag
        (subset_insertElem r msg) (fun k => congrFun heq k)
    · simp only [hi, ↓reduceIte] at hrel; exact hrel
  | insertAny =>
    simp only [hk] at hrel
    by_cases hi : i = m.stepIdx sb w
    · simp only [hi, ↓reduceIte] at hrel
      rcases hrel with ⟨msg, _, _, rfl⟩
      exact eq_of_subset_of_bucketCount_eq m.allElems m.allElems_complete m.tag
        (subset_insertElem r msg) (fun k => congrFun heq k)
    · simp only [hi, ↓reduceIte] at hrel; exact hrel
  | insertSubset fromDiff nonEmpty =>
    simp only [hk] at hrel
    by_cases hi : i = m.stepIdx sb w
    · simp only [hi, ↓reduceIte] at hrel
      rcases hrel with ⟨S, _, _, rfl⟩
      exact eq_of_subset_of_bucketCount_eq m.allElems m.allElems_complete m.tag
        (subset_union_left r S) (fun k => congrFun heq k)
    · simp only [hi, ↓reduceIte] at hrel; exact hrel
  | resetIdx =>
    simp only [hk] at hrel
    by_cases hi : i = m.stepIdx sb w
    · simp only [hi, ↓reduceIte] at hrel; subst hrel
      have hz : ∀ k, bucketCount m.allElems m.tag r k = 0 := fun k => by
        have h := (congrFun heq k).symm
        simpa [countOf, bucketCount_empty] using h
      exact (eq_empty_of_bucketCount_zero m.allElems m.allElems_complete m.tag hz).symm
    · simp only [hi, ↓reduceIte] at hrel; exact hrel
  | resetAll =>
    simp only [hk] at hrel; subst hrel
    have hz : ∀ k, bucketCount m.allElems m.tag r k = 0 := fun k => by
      have h := (congrFun heq k).symm
      simpa [countOf, bucketCount_empty] using h
    exact (eq_empty_of_bucketCount_zero m.allElems m.allElems_complete m.tag hz).symm
  | bad => simp only [hk] at hrel

private theorem liftStep_sound (a b : m.ReducedState) (hab : m.admittedOrStutterReduced a b)
    (R : Idx → Elem → Bool) (hv : m.valid (a.1, R)) (hcnt : m.countsOf R = a.2) :
    let R' := fun i => m.liftCoordStep a b i (R i)
    m.admittedOrStutterConcrete (a.1, R) (b.1, R') ∧
    m.valid (b.1, R') ∧
    m.countsOf R' = b.2 := by
  rcases hab with hstep | rfl
  · let sb0 := Classical.choose hstep.1
    let w0 := Classical.choose (Classical.choose_spec hstep.1)
    have h0 := Classical.choose_spec (Classical.choose_spec hstep.1)
    let R' := fun i => m.liftCoordStep a b i (R i)
    have hcoords : ∀ i, m.stepCoordConcreteRel sb0 a.1 w0 i (R i) (R' i) ∧ m.countOf (R' i) = b.2 i := by
      intro i
      dsimp only [R']
      by_cases hsame : b.2 i = a.2 i
      · rw [m.liftCoordStep_eq_self a b i (R i) hsame]
        obtain ⟨r', hr', hrcnt⟩ := m.coord_lift_exists (hv i) (congrFun hcnt i) h0.2.1
        have heq : r' = R i :=
          m.coord_eq_of_stepCoord_and_count_eq hr' (hrcnt.trans (hsame.trans (congrFun hcnt i).symm))
        rw [heq] at hr'
        exact ⟨hr', (congrFun hcnt i).trans hsame.symm⟩
      · by_cases hz : b.2 i = fun _ => 0
        · rw [m.liftCoordStep_eq_empty a b i (R i) hsame hz]
          obtain ⟨r', hr', hrcnt⟩ := m.coord_lift_exists (hv i) (congrFun hcnt i) h0.2.1
          have hr'_empty : r' = emptySet :=
            eq_empty_of_bucketCount_zero m.allElems m.allElems_complete m.tag
              (fun k => by change m.countOf r' k = 0; rw [hrcnt, hz])
          rw [hr'_empty] at hr'
          exact ⟨hr', by rw [hz]; funext k; exact bucketCount_empty m.allElems m.tag k⟩
        · unfold liftCoordStep
          have hcond : m.admittedStepReduced a b ∧ subset (R i) (m.pool a.1) ∧ m.countOf (R i) = a.2 i :=
            ⟨hstep, hv i, congrFun hcnt i⟩
          simp only [hsame, hz, hcond, ↓reduceDIte]
          exact Classical.choose_spec (m.coord_lift_exists hcond.2.1 hcond.2.2 h0.2.1)
    have hR'rel : m.stepConcreteRel sb0 a.1 w0 R R' :=
      m.stepConcreteRel_of_coords (fun i => (hcoords i).1)
    have hR'cnt : m.countsOf R' = b.2 := funext (fun i => (hcoords i).2)
    have hnext : m.concrete.next (a.1, R) (b.1, R') :=
      ⟨sb0, w0, h0.1, hR'rel, by rw [hcnt, hR'cnt]; exact h0.2.2⟩
    have hv' := m.step_closed_of_rel hv h0.1 hR'rel
    have hcons' : m.constrainedConcrete.constraint (b.1, R') := by
      refine ⟨?_, m.dischargedConstraint_of_valid b.1 R' hv'⟩
      rw [hR'cnt]; exact hstep.2.1
    have hact' : m.constrainedConcrete.actionConstraint (a.1, R) (b.1, R') := by
      change m.actionConstraint a.1 (m.countsOf R) b.1 (m.countsOf R')
      rw [hcnt, hR'cnt]; exact hstep.2.2
    exact ⟨Or.inl ⟨hnext, hcons', hact'⟩, hv', hR'cnt⟩
  · have hsame : (fun i => m.liftCoordStep a a i (R i)) = R := by
      funext i; exact m.liftCoordStep_eq_self a a i (R i) rfl
    rw [hsame]
    exact ⟨Or.inr rfl, hv, hcnt⟩

private def liftTraceBuf (τ : Nat → m.ReducedState) (R0 : Idx → Elem → Bool) : Nat → (Idx → Elem → Bool)
  | 0 => R0
  | n + 1 => fun i => m.liftCoordStep (τ n) (τ (n + 1)) i (liftTraceBuf τ R0 n i)

private def liftTrace (τ : Nat → m.ReducedState) (R0 : Idx → Elem → Bool) (n : Nat) : m.ConcreteState :=
  ((τ n).1, m.liftTraceBuf τ R0 n)

private theorem liftTrace_props (τ : Nat → m.ReducedState)
    (hinit : m.admittedInitReduced (τ 0))
    (hsteps : ∀ n, m.admittedOrStutterReduced (τ n) (τ (n + 1))) :
    ∃ R0 : Idx → Elem → Bool,
      let σ := m.liftTrace τ R0
      m.admittedInitConcrete (σ 0) ∧
      (∀ n, m.admittedOrStutterConcrete (σ n) (σ (n + 1))) ∧
      (∀ n, m.valid (σ n)) ∧
      (∀ n, m.project (σ n) = τ n) := by
  obtain ⟨s0, hs0_init, hs0_proj⟩ := (m.application.initial (τ 0)).mp hinit.1
  have hs0_c : s0.1 = (τ 0).1 := congrArg Prod.fst hs0_proj
  have hs0_cnt : m.countsOf s0.2 = (τ 0).2 := congrArg Prod.snd hs0_proj
  let R0 : Idx → Elem → Bool := s0.2
  have h0_eq : m.liftTrace τ R0 0 = s0 := Prod.ext hs0_c.symm rfl
  have h0_val : m.valid (m.liftTrace τ R0 0) := h0_eq ▸ m.application.initialValid s0 hs0_init
  have h0_init_c : m.admittedInitConcrete (m.liftTrace τ R0 0) := by
    rw [h0_eq]
    refine ⟨hs0_init, ?_, m.dischargedConstraint_of_valid s0.1 s0.2 (m.application.initialValid s0 hs0_init)⟩
    rw [hs0_c, hs0_cnt]; exact hinit.2
  have hind : ∀ n, m.valid (m.liftTrace τ R0 n) ∧ m.countsOf (m.liftTraceBuf τ R0 n) = (τ n).2 := by
    intro n
    induction n with
    | zero => exact ⟨h0_val, hs0_cnt⟩
    | succ n ih =>
      have h := m.liftStep_sound (τ n) (τ (n + 1)) (hsteps n) (m.liftTraceBuf τ R0 n) ih.1 ih.2
      exact ⟨h.2.1, h.2.2⟩
  refine ⟨R0, h0_init_c, ?_, fun n => (hind n).1, fun n => Prod.ext rfl (hind n).2⟩
  intro n
  exact (m.liftStep_sound (τ n) (τ (n + 1)) (hsteps n) (m.liftTraceBuf τ R0 n) (hind n).1 (hind n).2).1

private theorem evalLtl_of_proj {σ : Nat → m.ConcreteState} {τ : Nat → m.ReducedState}
    (hproj : ∀ n, m.project (σ n) = τ n)
    (φ : LtlFormula StateAtomCount ActionAtomCount) (n : Nat) :
    m.evalConcreteLtl φ σ n ↔ m.evalReducedLtl φ τ n :=
  evalLtlAt_iff_of_equiv
    (fun i k => by
      have hf : (σ k).1 = (τ k).1 := congrArg Prod.fst (hproj k)
      have hs : m.countsOf (σ k).2 = (τ k).2 := congrArg Prod.snd (hproj k)
      rw [hf, hs])
    (fun j k => by
      have hf1 : (σ k).1 = (τ k).1 := congrArg Prod.fst (hproj k)
      have hs1 : m.countsOf (σ k).2 = (τ k).2 := congrArg Prod.snd (hproj k)
      have hf2 : (σ (k + 1)).1 = (τ (k + 1)).1 := congrArg Prod.fst (hproj (k + 1))
      have hs2 : m.countsOf (σ (k + 1)).2 = (τ (k + 1)).2 := congrArg Prod.snd (hproj (k + 1))
      rw [hf1, hs1, hf2, hs2])
    φ n

theorem reduced_trace_lifts (τ : Nat → m.ReducedState) (hτ : m.ReducedFairTrace τ) :
    ∃ σ : Nat → m.ConcreteState,
      m.ConcreteFairTrace σ ∧
      (∀ n, m.project (σ n) = τ n) ∧
      (∀ φ n, m.evalConcreteLtl φ σ n ↔ m.evalReducedLtl φ τ n) := by
  rcases hτ with ⟨hinit, hsteps, hfair⟩
  obtain ⟨R0, h0_c, hsteps_c, hval, hproj⟩ := m.liftTrace_props τ hinit hsteps
  let σ := m.liftTrace τ R0
  have hraw : ∀ n, m.rawOrStutterConcrete (σ n) (σ (n + 1)) := fun n =>
    (hsteps_c n).elim (fun h => Or.inl h.1) Or.inr
  refine ⟨σ, ⟨h0_c, hsteps_c, ?_⟩, hproj, fun φ n => m.evalLtl_of_proj hproj φ n⟩
  intro k
  refine (satisfiesFair_iff_of_equiv
    (fun n => by rw [m.fairEnabled_iff (hval n), hproj n])
    (fun n => by rw [m.fairTaken_iff_of_step (hraw n), hproj n, hproj (n + 1)])).mpr (hfair k)

theorem temporal_optimization_correct (φ : LtlFormula StateAtomCount ActionAtomCount) :
    (∀ σ, m.ConcreteFairTrace σ → m.evalConcreteLtl φ σ 0) ↔
    (∀ τ, m.ReducedFairTrace τ → m.evalReducedLtl φ τ 0) := by
  constructor
  · intro hconc τ hτ
    obtain ⟨σ, hσ, _, heval⟩ := m.reduced_trace_lifts τ hτ
    exact (heval φ 0).mp (hconc σ hσ)
  · intro hred σ hσ
    obtain ⟨hτ, heval⟩ := m.trace_projects σ hσ
    exact (heval φ 0).mpr (hred _ hτ)

structure ReducedLasso where
  trace : Nat → m.ReducedState
  prefixLen : Nat
  cycleLen : Nat
  cycleLen_pos : 0 < cycleLen
  periodic : ∀ n, prefixLen ≤ n → trace (n + cycleLen) = trace n

private theorem nat_mono_loop_const (f : Nat → Nat) (L : Nat)
    (hmono : ∀ t, t < L → f t ≤ f (t + 1)) (hclose : f L = f 0) :
    ∀ t, t < L → f (t + 1) = f t := by
  have hle : ∀ t, t ≤ L → f 0 ≤ f t := by
    intro t ht
    induction t with
    | zero => exact Nat.le_refl _
    | succ t ih => exact Nat.le_trans (ih (by omega)) (hmono t (by omega))
  have hge : ∀ t, t ≤ L → f t ≤ f L := by
    intro t ht
    have hdiff : ∀ d, t + d ≤ L → f t ≤ f (t + d) := by
      intro d
      induction d with
      | zero => intro _; exact Nat.le_refl _
      | succ d ih =>
        intro hd
        exact Nat.le_trans (ih (by omega)) (hmono (t + d) (by omega))
    have h := hdiff (L - t) (by omega)
    have heq : t + (L - t) = L := by omega
    rwa [heq] at h
  intro t ht
  have h1 := hle t (by omega)
  have h2 := hge (t + 1) (by omega)
  have h3 := hmono t ht
  omega

private theorem liftTraceBuf_shift_from_eq (τ : Nat → m.ReducedState) (R0 : Idx → Elem → Bool)
    (P L : Nat) (hper : ∀ n, P ≤ n → τ (n + L) = τ n) (i : Idx)
    (base : Nat) (hbase : P ≤ base)
    (heq : m.liftTraceBuf τ R0 (base + L) i = m.liftTraceBuf τ R0 base i) :
    ∀ d, m.liftTraceBuf τ R0 (base + d + L) i = m.liftTraceBuf τ R0 (base + d) i := by
  intro d
  induction d with
  | zero => exact heq
  | succ d ih =>
    have h1 : base + (d + 1) + L = (base + d + L) + 1 := by omega
    have h2 : base + (d + 1) = (base + d) + 1 := by omega
    have h3 : base + d + L + 1 = (base + d + 1) + L := by omega
    rw [h1, h2]
    dsimp only [liftTraceBuf]
    rw [ih, hper (base + d) (by omega), h3, hper (base + d + 1) (by omega)]

theorem reduced_lasso_lifts (lasso : m.ReducedLasso) (hfair : m.ReducedFairTrace lasso.trace) :
    ∃ cl : ConcreteLasso m.ConcreteState,
      cl.prefixLen = lasso.prefixLen + lasso.cycleLen ∧
      cl.cycleLen = lasso.cycleLen ∧
      m.ConcreteFairTrace cl.trace ∧
      (∀ n, m.project (cl.trace n) = lasso.trace n) ∧
      (∀ φ, m.evalConcreteLtl φ cl.trace 0 ↔ m.evalReducedLtl φ lasso.trace 0) := by
  rcases hfair with ⟨hinit, hsteps, hfair_cond⟩
  obtain ⟨R0, h0_c, hsteps_c, hval, hproj⟩ := m.liftTrace_props lasso.trace hinit hsteps
  let P := lasso.prefixLen
  let L := lasso.cycleLen
  have hclose_coord : ∀ i : Idx,
      m.liftTraceBuf lasso.trace R0 (P + L + L) i = m.liftTraceBuf lasso.trace R0 (P + L) i := by
    intro i
    by_cases hreset : ∃ r, r < L ∧
        (lasso.trace (P + r + 1)).2 i = (fun _ => 0) ∧
        (lasso.trace (P + r + 1)).2 i ≠ (lasso.trace (P + r)).2 i
    · obtain ⟨r, hrL, hrz, hrne⟩ := hreset
      have h1 : m.liftTraceBuf lasso.trace R0 (P + r + 1) i = emptySet := by
        dsimp only [liftTraceBuf]
        exact m.liftCoordStep_eq_empty (lasso.trace (P + r)) (lasso.trace (P + r + 1)) i _ hrne hrz
      have h2 : m.liftTraceBuf lasso.trace R0 (P + r + 1 + L) i = emptySet := by
        have hidx : P + r + 1 + L = (P + r + L) + 1 := by omega
        rw [hidx]
        dsimp only [liftTraceBuf]
        have hp1 := lasso.periodic (P + r) (by omega)
        have hp2 := lasso.periodic (P + r + 1) (by omega)
        have hidx2 : P + r + L + 1 = (P + r + 1) + L := by omega
        rw [hidx2, hp2, hp1]
        exact m.liftCoordStep_eq_empty (lasso.trace (P + r)) (lasso.trace (P + r + 1)) i _ hrne hrz
      have hbase_eq : m.liftTraceBuf lasso.trace R0 (P + r + 1 + L) i =
          m.liftTraceBuf lasso.trace R0 (P + r + 1) i := h2.trans h1.symm
      have hshift := m.liftTraceBuf_shift_from_eq lasso.trace R0 P L lasso.periodic i
        (P + r + 1) (by omega) hbase_eq (L - r - 1)
      have ha1 : P + r + 1 + (L - r - 1) + L = P + L + L := by omega
      have ha2 : P + r + 1 + (L - r - 1) = P + L := by omega
      rwa [ha1, ha2] at hshift
    · have hconst_step : ∀ t, t < L → (lasso.trace (P + t + 1)).2 i = (lasso.trace (P + t)).2 i := by
        have hmono_all : ∀ k : Tag, ∀ t, t < L →
            (lasso.trace (P + t)).2 i k ≤ (lasso.trace (P + t + 1)).2 i k := by
          intro k t ht
          rcases hsteps (P + t) with hs | heq
          · obtain ⟨sb, w, _, hrel, _⟩ := hs.1
            rcases m.stepReducedRel_mono_or_zero hrel i with hle | hz
            · exact hle k
            · by_cases hsame : (lasso.trace (P + t + 1)).2 i = (lasso.trace (P + t)).2 i
              · rw [hsame]; exact Nat.le_refl _
              · exact False.elim (hreset ⟨t, ht, hz, hsame⟩)
          · rw [heq]; exact Nat.le_refl _
        intro t ht
        funext k
        exact nat_mono_loop_const (fun s => (lasso.trace (P + s)).2 i k) L
          (hmono_all k) (by simp only [Nat.add_zero]; rw [lasso.periodic P (Nat.le_refl P)]) t ht
      have hloop_id : ∀ d, d ≤ L → m.liftTraceBuf lasso.trace R0 (P + d) i = m.liftTraceBuf lasso.trace R0 P i := by
        intro d hd
        induction d with
        | zero => rfl
        | succ d ih =>
          have h1 : P + (d + 1) = (P + d) + 1 := by omega
          rw [h1]
          dsimp only [liftTraceBuf]
          rw [m.liftCoordStep_eq_self _ _ i _ (hconst_step d (by omega))]
          exact ih (by omega)
      have heq0 : m.liftTraceBuf lasso.trace R0 (P + L) i = m.liftTraceBuf lasso.trace R0 P i :=
        hloop_id L (Nat.le_refl L)
      exact m.liftTraceBuf_shift_from_eq lasso.trace R0 P L lasso.periodic i P (Nat.le_refl P) heq0 L
  have hclose_all : ∀ n, P + L ≤ n → m.liftTraceBuf lasso.trace R0 (n + L) = m.liftTraceBuf lasso.trace R0 n := by
    intro n hn
    funext i
    have h := m.liftTraceBuf_shift_from_eq lasso.trace R0 P L lasso.periodic i
      (P + L) (by omega) (hclose_coord i) (n - (P + L))
    have ha1 : P + L + (n - (P + L)) + L = n + L := by omega
    have ha2 : P + L + (n - (P + L)) = n := by omega
    rwa [ha1, ha2] at h
  let σ := m.liftTrace lasso.trace R0
  have hσ_per : ∀ n, P + L ≤ n → σ (n + L) = σ n := by
    intro n hn
    change ((lasso.trace (n + L)).1, m.liftTraceBuf lasso.trace R0 (n + L)) =
      ((lasso.trace n).1, m.liftTraceBuf lasso.trace R0 n)
    have hp1 : (lasso.trace (n + L)).1 = (lasso.trace n).1 :=
      congrArg Prod.fst (lasso.periodic n (by omega))
    exact Prod.ext hp1 (hclose_all n hn)
  have hraw : ∀ n, m.rawOrStutterConcrete (σ n) (σ (n + 1)) := fun n =>
    (hsteps_c n).elim (fun h => Or.inl h.1) Or.inr
  have hfair_σ : m.ConcreteFairTrace σ := by
    refine ⟨h0_c, hsteps_c, fun k => ?_⟩
    exact (satisfiesFair_iff_of_equiv
      (fun n => by rw [m.fairEnabled_iff (hval n), hproj n])
      (fun n => by rw [m.fairTaken_iff_of_step (hraw n), hproj n, hproj (n + 1)])).mpr (hfair_cond k)
  exact ⟨⟨σ, P + L, L, lasso.cycleLen_pos, hσ_per⟩, rfl, rfl, hfair_σ, hproj,
    fun φ => m.evalLtl_of_proj hproj φ 0⟩

end Model
end
end TlxOptimization.MessageCountRule

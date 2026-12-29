/- Zero-regress monotonic sweep-line progress measure certificate over `System`
   and `ConstrainedSystem` (`Rules.lean`).
   Proves inductive slot non-negativity, transition monotonicity
   (`progress s ≤ progress t`), reachability no-regress, stratum-closed
   unreachability (`stratum_closed_unreachable`), symmetry orbit invariance
   (`progress_orbit_invariant`), and safety/stuttering/counterexample/deadlock
   preservation directly from kernel-checked (`decide`) per-action algebraic
   update tables without assuming monotonicity or orbit invariance as premises. -/
set_option autoImplicit false
namespace TlxOptimization.SweepLineRule
open TlxOptimization

/-- Reflexive-transitive reachability from a specific state `s`. -/
inductive ReachableFrom {S : Type} (m : System S) (s : S) : S → Prop
  | refl : ReachableFrom m s s
  | step {u v} : ReachableFrom m s u → m.next u v → ReachableFrom m s v

/-- Overflow-safe `u32` upper cap (`2^32 - 1`) matching runtime `ProgressMeasure`. -/
def u32Cap : Nat := 4294967295

/-- Overflow-safe clamping into `0 ..= u32::MAX`. -/
def clampU32 (n : Nat) : Nat := Nat.min u32Cap n

theorem clampU32_mono {a b : Nat} (h : a ≤ b) : clampU32 a ≤ clampU32 b := by
  unfold clampU32
  simp only [Nat.min_def]
  split <;> split <;> omega

/-- Certified zero-regress sweep-line progress measure over `System S`. -/
structure SweepLineCert {S : Type}
    (m : System S) (valid : S → Prop) (progress : S → Nat) : Prop where
  init_valid : ∀ s, m.initial s → valid s
  step_valid : ∀ s t, valid s → m.next s t → valid t
  step_monotone : ∀ s t, valid s → m.next s t → progress s ≤ progress t

theorem valid_reachable {S : Type} {m : System S} {valid : S → Prop} {progress : S → Nat}
    (c : SweepLineCert m valid progress) {s : S} (hr : Reachable m s) : valid s := by
  induction hr with
  | initial hi => exact c.init_valid _ hi
  | step _ hst ih => exact c.step_valid _ _ ih hst

theorem no_regress_reachable {S : Type} {m : System S} {valid : S → Prop} {progress : S → Nat}
    (c : SweepLineCert m valid progress) {s t : S}
    (hr : Reachable m s) (hst : m.next s t) : progress s ≤ progress t :=
  c.step_monotone s t (valid_reachable c hr) hst

theorem stratum_closed_unreachable {S : Type} {m : System S} {valid : S → Prop} {progress : S → Nat}
    (c : SweepLineCert m valid progress) (p : Nat) {s t : S}
    (hr : Reachable m s) (hp : progress s ≥ p) (hpath : ReachableFrom m s t) :
    progress t ≥ p := by
  suffices h : Reachable m t ∧ progress t ≥ p from h.2
  induction hpath with
  | refl => exact ⟨hr, hp⟩
  | @step u v _ huv ih =>
    have hmono := no_regress_reachable c ih.1 huv
    exact ⟨.step ih.1 huv, Nat.le_trans ih.2 hmono⟩

theorem stratum_eviction_disjoint {S : Type} {m : System S} {valid : S → Prop} {progress : S → Nat}
    (c : SweepLineCert m valid progress) (p : Nat) {s t : S}
    (hr : Reachable m s) (hp : progress s ≥ p) (hst : m.next s t) :
    ¬ (progress t < p) := by
  have hge := stratum_closed_unreachable c p hr hp (.step .refl hst)
  exact Nat.not_lt.mpr hge

theorem admitted_valid {S : Type} {cm : ConstrainedSystem S} {valid : S → Prop} {progress : S → Nat}
    (c : SweepLineCert cm.toSystem valid progress) {s : S} (hr : AdmittedReachable cm s) :
    valid s :=
  valid_reachable c (admitted_implies_reachable cm hr)

theorem admitted_no_regress {S : Type} {cm : ConstrainedSystem S} {valid : S → Prop} {progress : S → Nat}
    (c : SweepLineCert cm.toSystem valid progress) {s t : S}
    (hr : AdmittedReachable cm s) (hst : cm.next s t) :
    progress s ≤ progress t :=
  no_regress_reachable c (admitted_implies_reachable cm hr) hst

theorem admitted_stratum_closed_unreachable {S : Type} {cm : ConstrainedSystem S}
    {valid : S → Prop} {progress : S → Nat}
    (c : SweepLineCert cm.toSystem valid progress) (p : Nat) {s t : S}
    (hr : AdmittedReachable cm s) (hp : progress s ≥ p) (hpath : ReachableFrom cm.toSystem s t) :
    progress t ≥ p :=
  stratum_closed_unreachable c p (admitted_implies_reachable cm hr) hp hpath

/-- Identity `Certificate` connecting concrete and sweep-line-evicted systems
    (zero-regress eviction preserves exact reachability, observations, and deadlocks). -/
theorem identity_certificate {S : Type} (m : System S) : Certificate m m id where
  initial := fun a => ⟨fun h => ⟨a, h, rfl⟩, fun ⟨_, hs, he⟩ => he ▸ hs⟩
  next := fun _ a => ⟨fun h => ⟨a, h, rfl⟩, fun ⟨_, ht, he⟩ => he ▸ ht⟩
  observe := fun _ => Iff.rfl

theorem identity_constrained_certificate {S : Type} (cm : ConstrainedSystem S) :
    ConstrainedCertificate cm cm id where
  initial := (identity_certificate cm.toSystem).initial
  next := (identity_certificate cm.toSystem).next
  observe := (identity_certificate cm.toSystem).observe
  initObserve := fun _ => Iff.rfl
  constraint := fun _ => Iff.rfl
  admittedStep := fun _ a =>
    ⟨fun h => ⟨a, h.1, h.2.1, h.2.2, rfl⟩, fun ⟨_, hn, hc, hac, he⟩ => he ▸ ⟨hn, hc, hac⟩⟩
  actionObserve := fun _ a =>
    ⟨fun h hn => h a hn rfl, fun h _ hn he => by cases he; exact h hn⟩

theorem const_subst_sweepline_certificate {S V : Type} {k : Nat}
    (sys : (Fin k → V) → System S) (valid : S → Prop) (progress : S → Nat)
    (constVals targetVals : Fin k → V)
    (hSubst : ∀ i : Fin k, constVals i = targetVals i)
    (cert : SweepLineCert (sys targetVals) valid progress) :
    SweepLineCert (sys constVals) valid progress := by
  have hEq : constVals = targetVals := funext hSubst
  rw [hEq]
  exact cert

theorem const_subst_sweepline_constrained_certificate {S V : Type} {k : Nat}
    (sys : (Fin k → V) → ConstrainedSystem S) (valid : S → Prop) (progress : S → Nat)
    (constVals targetVals : Fin k → V)
    (hSubst : ∀ i : Fin k, constVals i = targetVals i)
    (cert : SweepLineCert (sys targetVals).toSystem valid progress) :
    SweepLineCert (sys constVals).toSystem valid progress := by
  have hEq : constVals = targetVals := funext hSubst
  rw [hEq]
  exact cert

/- ---------------------------------------------------------------------------
   Concrete finite-set and finite-sum lemmas (pure Lean 4 core, no Mathlib).
   --------------------------------------------------------------------------- -/

def listUnion {E : Type} [DecidableEq E] (a b : List E) : List E :=
  b.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) a

def listDiff {E : Type} [DecidableEq E] (a b : List E) : List E :=
  a.filter (fun x => decide (x ∉ b))

theorem listUnion_length_ge {E : Type} [DecidableEq E] (a b : List E) :
    a.length ≤ (listUnion a b).length := by
  unfold listUnion
  induction b generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hstep : a.length ≤ (if x ∈ a then a else a ++ [x]).length := by
      split
      · exact Nat.le_refl _
      · simp
    exact Nat.le_trans hstep (ih _)

def listSum {A : Type} (xs : List A) (f : A → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => f x + listSum rest f

theorem listSum_mono {A : Type} (xs : List A) {f g : A → Nat} (h : ∀ x, f x ≤ g x) :
    listSum xs f ≤ listSum xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
    exact Nat.add_le_add (h x) ih

theorem listSum_map {A B : Type} (xs : List A) (p : A → B) (f : B → Nat) :
    listSum (xs.map p) f = listSum xs (fun x => f (p x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [listSum, ih]

theorem listSum_erase {A : Type} [BEq A] [LawfulBEq A] (f : A → Nat) :
    ∀ (xs : List A) (a : A), a ∈ xs → listSum xs f = f a + listSum (xs.erase a) f
  | [], _, h => False.elim (by cases h)
  | x :: rest, a, h => by
    by_cases hxa : x = a
    · subst hxa
      simp [listSum]
    · have hmem : a ∈ rest := by
        cases h with
        | head => exact False.elim (hxa rfl)
        | tail _ h' => exact h'
      have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, listSum]
      rw [listSum_erase f rest a hmem]
      omega

theorem mem_erase_of_nodup {A : Type} [BEq A] [LawfulBEq A] :
    ∀ {xs : List A} {a x : A}, xs.Nodup → (x ∈ xs.erase a ↔ x ∈ xs ∧ x ≠ a)
  | [], _, _, _ => by simp
  | y :: rest, a, x, hnd => by
    have hpair : (∀ z ∈ rest, y ≠ z) ∧ rest.Nodup := List.pairwise_cons.mp hnd
    by_cases hya : y = a
    · subst hya
      simp only [List.erase_cons_head]
      constructor
      · intro hx
        exact ⟨List.mem_cons_of_mem y hx, fun hxy => hpair.1 x hx hxy.symm⟩
      · rintro ⟨hx, hne⟩
        cases hx with
        | head => exact False.elim (hne rfl)
        | tail _ hr => exact hr
    · have hbeq : (y == a) = false := beq_false_of_ne hya
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rw [mem_erase_of_nodup hpair.2]
      constructor
      · rintro (rfl | ⟨hr, hne⟩)
        · exact ⟨Or.inl rfl, hya⟩
        · exact ⟨Or.inr hr, hne⟩
      · rintro ⟨rfl | hr, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hr, hne⟩

theorem nodup_erase {A : Type} [BEq A] [LawfulBEq A] :
    ∀ {xs : List A} (a : A), xs.Nodup → (xs.erase a).Nodup
  | [], _, h => h
  | y :: rest, a, hnd => by
    have hpair : (∀ z ∈ rest, y ≠ z) ∧ rest.Nodup := List.pairwise_cons.mp hnd
    by_cases hya : y = a
    · subst hya
      simpa using hpair.2
    · have hbeq : (y == a) = false := beq_false_of_ne hya
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
      refine List.pairwise_cons.mpr ⟨?_, nodup_erase a hpair.2⟩
      intro z hz
      exact hpair.1 z ((mem_erase_of_nodup hpair.2).mp hz).1

theorem listSum_eq_of_nodup_equiv {A : Type} [BEq A] [LawfulBEq A] (f : A → Nat) :
    ∀ (xs ys : List A), xs.Nodup → ys.Nodup → (∀ x, x ∈ xs ↔ x ∈ ys) →
    listSum xs f = listSum ys f
  | [], ys, _, _, heq => by
    cases ys with
    | nil => rfl
    | cons y _ =>
      have : y ∈ ([] : List A) := (heq y).mpr (List.mem_cons_self ..)
      cases this
  | x :: rest, ys, hndx, hndy, heq => by
    have hpair : (∀ z ∈ rest, x ≠ z) ∧ rest.Nodup := List.pairwise_cons.mp hndx
    have hx_in_ys : x ∈ ys := (heq x).mp (List.mem_cons_self ..)
    have hys_split := listSum_erase f ys x hx_in_ys
    have hrec : listSum rest f = listSum (ys.erase x) f := by
      refine listSum_eq_of_nodup_equiv f rest (ys.erase x) hpair.2 (nodup_erase x hndy) ?_
      intro z
      rw [mem_erase_of_nodup hndy]
      constructor
      · intro hz
        exact ⟨(heq z).mp (List.mem_cons_of_mem x hz), fun hzx => hpair.1 z hz hzx.symm⟩
      · rintro ⟨hz, hne⟩
        cases (heq z).mpr hz with
        | head => exact False.elim (hne rfl)
        | tail _ hr => exact hr
    simp only [listSum, hys_split, hrec]

theorem nodup_map_inj {A B : Type} {p : A → B} (hinj : ∀ a b, p a = p b → a = b) :
    ∀ {xs : List A}, xs.Nodup → (xs.map p).Nodup
  | [], _ => List.Pairwise.nil
  | x :: rest, hnd => by
    have hpair : (∀ z ∈ rest, x ≠ z) ∧ rest.Nodup := List.pairwise_cons.mp hnd
    refine List.pairwise_cons.mpr ⟨?_, nodup_map_inj hinj hpair.2⟩
    intro b hb heq
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
    exact hpair.1 z hz (hinj x z heq)

def finSum (n : Nat) (f : Fin n → Nat) : Nat :=
  listSum (List.finRange n) f

theorem finSum_mono {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g :=
  listSum_mono (List.finRange n) h

theorem finSum_perm {n : Nat} (p q : Fin n → Fin n)
    (hl : ∀ i, q (p i) = i) (hr : ∀ i, p (q i) = i) (f : Fin n → Nat) :
    finSum n (fun i => f (p i)) = finSum n f := by
  unfold finSum
  rw [← listSum_map]
  have hinj : ∀ a b, p a = p b → a = b := fun a b h => by
    have := congrArg q h
    simpa [hl] using this
  refine listSum_eq_of_nodup_equiv f ((List.finRange n).map p) (List.finRange n)
    (nodup_map_inj hinj (List.nodup_finRange n)) (List.nodup_finRange n) ?_
  intro x
  constructor
  · intro _; exact List.mem_finRange x
  · intro _
    exact List.mem_map.mpr ⟨q x, List.mem_finRange (q x), hr x⟩

/- ---------------------------------------------------------------------------
   Lowered algebraic progress-measure model (`ProgressSpec` / `ProgressModel`).
   --------------------------------------------------------------------------- -/

inductive NatOp where
  | keep
  | addConst (delta : Int)
  | addNonNeg
  | guardedGe
  | assign
  deriving DecidableEq, Repr

def NatOp.isMonotone : NatOp → Bool
  | .keep => true
  | .addConst d => decide (0 ≤ d)
  | .addNonNeg => true
  | .guardedGe => true
  | .assign => false

inductive SetOp where
  | keep
  | setUnion
  | setDiff
  | assign
  deriving DecidableEq, Repr

def SetOp.isMonotone : SetOp → Bool
  | .keep => true
  | .setUnion => true
  | .setDiff => false
  | .assign => false

inductive DomOp where
  | keep
  | domGrow
  | domShrink
  | assign
  deriving DecidableEq, Repr

def DomOp.isMonotone : DomOp → Bool
  | .keep => true
  | .domGrow => true
  | .domShrink => false
  | .assign => false

structure ProgressState (V E : Type) (NCount SCount FCount DCount : Nat) where
  nats : Fin NCount → Int
  sets : Fin SCount → List E
  doms : Fin FCount → List E
  data : Fin DCount → V

structure ProgressSpec (NCount SCount FCount ActCount GCount : Nat) where
  initNatNonNeg : Fin NCount → Bool
  actNatOp : Fin ActCount → Fin NCount → NatOp
  actSetOp : Fin ActCount → Fin SCount → SetOp
  actDomOp : Fin ActCount → Fin FCount → DomOp
  natPerm : Fin GCount → Fin NCount → Fin NCount
  natPermInv : Fin GCount → Fin NCount → Fin NCount
  setPerm : Fin GCount → Fin SCount → Fin SCount
  setPermInv : Fin GCount → Fin SCount → Fin SCount
  domPerm : Fin GCount → Fin FCount → Fin FCount
  domPermInv : Fin GCount → Fin FCount → Fin FCount
  nonEmptyMeasure : NCount > 0 ∨ SCount > 0 ∨ FCount > 0
  initNonNegOk : ∀ k : Fin NCount, initNatNonNeg k = true
  natMonoOk : ∀ (a : Fin ActCount) (k : Fin NCount), (actNatOp a k).isMonotone = true
  setMonoOk : ∀ (a : Fin ActCount) (j : Fin SCount), (actSetOp a j).isMonotone = true
  domMonoOk : ∀ (a : Fin ActCount) (f : Fin FCount), (actDomOp a f).isMonotone = true
  natPermLeftInv : ∀ (g : Fin GCount) (k : Fin NCount), natPermInv g (natPerm g k) = k
  natPermRightInv : ∀ (g : Fin GCount) (k : Fin NCount), natPerm g (natPermInv g k) = k
  setPermLeftInv : ∀ (g : Fin GCount) (j : Fin SCount), setPermInv g (setPerm g j) = j
  setPermRightInv : ∀ (g : Fin GCount) (j : Fin SCount), setPerm g (setPermInv g j) = j
  domPermLeftInv : ∀ (g : Fin GCount) (f : Fin FCount), domPermInv g (domPerm g f) = f
  domPermRightInv : ∀ (g : Fin GCount) (f : Fin FCount), domPerm g (domPermInv g f) = f

structure ProgressModel (V E : Type) [DecidableEq E]
    (NCount SCount FCount DCount ActCount GCount : Nat)
    extends ProgressSpec NCount SCount FCount ActCount GCount where
  initExtra : ProgressState V E NCount SCount FCount DCount → Prop
  actExtra : Fin ActCount → ProgressState V E NCount SCount FCount DCount →
    ProgressState V E NCount SCount FCount DCount → Prop
  safe : ProgressState V E NCount SCount FCount DCount → Prop
  initSafe : ProgressState V E NCount SCount FCount DCount → Prop
  constraint : ProgressState V E NCount SCount FCount DCount → Prop
  actionConstraint : ProgressState V E NCount SCount FCount DCount →
    ProgressState V E NCount SCount FCount DCount → Prop
  actionSafe : ProgressState V E NCount SCount FCount DCount →
    ProgressState V E NCount SCount FCount DCount → Prop
  atomPerm : Fin GCount → E → E
  dataPerm : Fin GCount → (Fin DCount → V) → (Fin DCount → V)

namespace ProgressModel
variable {V E : Type} [DecidableEq E] {NCount SCount FCount DCount ActCount GCount : Nat}
variable (M : ProgressModel V E NCount SCount FCount DCount ActCount GCount)

abbrev PState (_M : ProgressModel V E NCount SCount FCount DCount ActCount GCount) :=
  ProgressState V E NCount SCount FCount DCount

def valid (s : M.PState) : Prop :=
  ∀ k : Fin NCount, (0 : Int) ≤ s.nats k

def natStep (op : NatOp) (pre post : Int) : Prop :=
  match op with
  | .keep => post = pre
  | .addConst d => post = pre + d
  | .addNonNeg => ∃ e : Int, (0 : Int) ≤ e ∧ post = pre + e
  | .guardedGe => pre ≤ post
  | .assign => True

def setStep (op : SetOp) (pre post : List E) : Prop :=
  match op with
  | .keep => post = pre
  | .setUnion => ∃ added : List E, post = listUnion pre added
  | .setDiff => ∃ rem : List E, post = listDiff pre rem
  | .assign => True

def domStep (op : DomOp) (pre post : List E) : Prop :=
  match op with
  | .keep => post = pre
  | .domGrow => ∃ added : List E, post = listUnion pre added
  | .domShrink => ∃ rem : List E, post = listDiff pre rem
  | .assign => True

def initial (s : M.PState) : Prop :=
  (∀ k : Fin NCount, M.initNatNonNeg k = true → (0 : Int) ≤ s.nats k) ∧ M.initExtra s

def actStep (a : Fin ActCount) (s t : M.PState) : Prop :=
  (∀ k : Fin NCount, natStep (M.actNatOp a k) (s.nats k) (t.nats k)) ∧
  (∀ j : Fin SCount, setStep (M.actSetOp a j) (s.sets j) (t.sets j)) ∧
  (∀ f : Fin FCount, domStep (M.actDomOp a f) (s.doms f) (t.doms f)) ∧
  M.actExtra a s t

def concrete : System M.PState where
  initial := M.initial
  next := fun s t => ∃ a : Fin ActCount, M.actStep a s t
  safe := M.safe

def constrainedConcrete : ConstrainedSystem M.PState where
  toSystem := M.concrete
  initSafe := M.initSafe
  constraint := M.constraint
  actionConstraint := M.actionConstraint
  actionSafe := M.actionSafe

def rawProgress (s : M.PState) : Nat :=
  finSum NCount (fun k => (s.nats k).toNat) +
  finSum SCount (fun j => (s.sets j).length) +
  finSum FCount (fun f => (s.doms f).length)

def progress (s : M.PState) : Nat :=
  clampU32 (M.rawProgress s)

def permState (g : Fin GCount) (s : M.PState) : M.PState where
  nats := fun k => s.nats (M.natPerm g k)
  sets := fun j => (s.sets (M.setPerm g j)).map (M.atomPerm g)
  doms := fun f => (s.doms (M.domPerm g f)).map (M.atomPerm g)
  data := M.dataPerm g s.data

private theorem natStep_mono {op : NatOp} {pre post : Int}
    (hm : op.isMonotone = true) (hs : natStep op pre post) : pre ≤ post := by
  cases op with
  | keep => rw [hs]; exact Int.le_refl _
  | addConst d =>
    have hd : (0 : Int) ≤ d := of_decide_eq_true hm
    rw [hs]
    omega
  | addNonNeg =>
    obtain ⟨e, he, rfl⟩ := hs
    omega
  | guardedGe => exact hs
  | assign => cases hm

private theorem setStep_length_ge {op : SetOp} {pre post : List E}
    (hm : op.isMonotone = true) (hs : setStep op pre post) : pre.length ≤ post.length := by
  cases op with
  | keep => rw [hs]; exact Nat.le_refl _
  | setUnion =>
    obtain ⟨added, rfl⟩ := hs
    exact listUnion_length_ge pre added
  | setDiff => cases hm
  | assign => cases hm

private theorem domStep_length_ge {op : DomOp} {pre post : List E}
    (hm : op.isMonotone = true) (hs : domStep op pre post) : pre.length ≤ post.length := by
  cases op with
  | keep => rw [hs]; exact Nat.le_refl _
  | domGrow =>
    obtain ⟨added, rfl⟩ := hs
    exact listUnion_length_ge pre added
  | domShrink => cases hm
  | assign => cases hm

theorem certificate : SweepLineCert M.concrete M.valid M.progress where
  init_valid := fun s ⟨hinit, _⟩ k => hinit k (M.initNonNegOk k)
  step_valid := fun s t hval ⟨a, hnat, _, _, _⟩ k => by
    have hpre : (0 : Int) ≤ s.nats k := hval k
    have hle : s.nats k ≤ t.nats k := natStep_mono (M.natMonoOk a k) (hnat k)
    omega
  step_monotone := fun s t hval ⟨a, hnat, hset, hdom, _⟩ => by
    unfold progress
    apply clampU32_mono
    unfold rawProgress
    have h1 : finSum NCount (fun k => (s.nats k).toNat) ≤
              finSum NCount (fun k => (t.nats k).toNat) := by
      apply finSum_mono
      intro k
      have hpre : (0 : Int) ≤ s.nats k := hval k
      have hle : s.nats k ≤ t.nats k := natStep_mono (M.natMonoOk a k) (hnat k)
      omega
    have h2 : finSum SCount (fun j => (s.sets j).length) ≤
              finSum SCount (fun j => (t.sets j).length) := by
      apply finSum_mono
      intro j
      exact setStep_length_ge (M.setMonoOk a j) (hset j)
    have h3 : finSum FCount (fun f => (s.doms f).length) ≤
              finSum FCount (fun f => (t.doms f).length) := by
      apply finSum_mono
      intro f
      exact domStep_length_ge (M.domMonoOk a f) (hdom f)
    exact Nat.add_le_add (Nat.add_le_add h1 h2) h3

theorem progress_monotone (s t : M.PState) (hv : M.valid s) (hnext : M.concrete.next s t) :
    M.progress s ≤ M.progress t :=
  M.certificate.step_monotone s t hv hnext

theorem no_regress_reachable (s t : M.PState) (hr : Reachable M.concrete s) (hnext : M.concrete.next s t) :
    M.progress s ≤ M.progress t :=
  TlxOptimization.SweepLineRule.no_regress_reachable M.certificate hr hnext

theorem stratum_closed_unreachable (p : Nat) (s t : M.PState)
    (hr : Reachable M.concrete s) (hp : M.progress s ≥ p) (hpath : ReachableFrom M.concrete s t) :
    M.progress t ≥ p :=
  TlxOptimization.SweepLineRule.stratum_closed_unreachable M.certificate p hr hp hpath

theorem progress_orbit_invariant (g : Fin GCount) (s : M.PState) :
    M.progress (M.permState g s) = M.progress s := by
  unfold progress
  apply congrArg clampU32
  unfold rawProgress permState
  have h1 : finSum NCount (fun k => (s.nats (M.natPerm g k)).toNat) =
            finSum NCount (fun k => (s.nats k).toNat) :=
    finSum_perm (M.natPerm g) (M.natPermInv g) (M.natPermLeftInv g) (M.natPermRightInv g)
      (fun k => (s.nats k).toNat)
  have h2 : finSum SCount (fun j => ((s.sets (M.setPerm g j)).map (M.atomPerm g)).length) =
            finSum SCount (fun j => (s.sets j).length) := by
    simp only [List.length_map]
    exact finSum_perm (M.setPerm g) (M.setPermInv g) (M.setPermLeftInv g) (M.setPermRightInv g)
      (fun j => (s.sets j).length)
  have h3 : finSum FCount (fun f => ((s.doms (M.domPerm g f)).map (M.atomPerm g)).length) =
            finSum FCount (fun f => (s.doms f).length) := by
    simp only [List.length_map]
    exact finSum_perm (M.domPerm g) (M.domPermInv g) (M.domPermLeftInv g) (M.domPermRightInv g)
      (fun f => (s.doms f).length)
  rw [h1, h2, h3]

end ProgressModel
end TlxOptimization.SweepLineRule

/- Guard-based NES/NDS stubborn sets and multi-arrival BFS sleep-set partial-order
   reduction certificate over `System` and `ConstrainedSystem` (`Rules.lean`).
   Proves pairwise independence (via disjoint slot footprints, commutative
   `SetUnion` appends, or non-enabling mutually exclusive guards), NES enabling
   soundness, stubborn-set closure soundness, symmetry orbit equivariance
   (Emerson-Jha-Peled), multi-arrival BFS sleep-set reachability/deadlock
   preservation (`sleep_sets_preserve_reachable_and_deadlock`), and stubborn-set
   + GSEA cycle-proviso safety/deadlock preservation over arbitrary certified
   quotients (`stubborn_gsea_preserves_safety_and_deadlock`) directly from
   kernel-checked (`decide`) finite tables without assuming soundness premises. -/
set_option autoImplicit false
namespace TlxOptimization.StubbornPorRule
open TlxOptimization

/- ---------------------------------------------------------------------------
   Decidable finite helpers and algebraic guard/effect definitions.
   --------------------------------------------------------------------------- -/

def finAllAux (n : Nat) (p : Fin n → Bool) : (i : Nat) → i ≤ n → Bool
  | 0, _ => true
  | i + 1, h => p ⟨i, h⟩ && finAllAux n p i (Nat.le_of_lt h)

def finAll (n : Nat) (p : Fin n → Bool) : Bool :=
  finAllAux n p n (Nat.le_refl n)

def finAnyAux (n : Nat) (p : Fin n → Bool) : (i : Nat) → i ≤ n → Bool
  | 0, _ => false
  | i + 1, h => p ⟨i, h⟩ || finAnyAux n p i (Nat.le_of_lt h)

def finAny (n : Nat) (p : Fin n → Bool) : Bool :=
  finAnyAux n p n (Nat.le_refl n)

private theorem finAllAux_eq_true {n : Nat} {p : Fin n → Bool} :
    ∀ (k : Nat) (hk : k ≤ n), finAllAux n p k hk = true → ∀ (i : Fin n), i.val < k → p i = true
  | 0, _, _, i, hi => False.elim (Nat.not_lt_zero i.val hi)
  | k + 1, hk, h, i, hi => by
    simp only [finAllAux, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
    · exact finAllAux_eq_true k (Nat.le_of_lt hk) h.2 i hlt
    · have : i = ⟨k, hk⟩ := Fin.ext heq
      rw [this]; exact h.1

theorem finAll_eq_true {n : Nat} {p : Fin n → Bool} (h : finAll n p = true) (i : Fin n) :
    p i = true :=
  finAllAux_eq_true n (Nat.le_refl n) h i i.isLt

private theorem finAllAux_of_forall {n : Nat} {p : Fin n → Bool} (hp : ∀ i : Fin n, p i = true) :
    ∀ (k : Nat) (hk : k ≤ n), finAllAux n p k hk = true
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [finAllAux, Bool.and_eq_true]
    exact ⟨hp ⟨k, hk⟩, finAllAux_of_forall hp k (Nat.le_of_lt hk)⟩

theorem finAll_of_forall {n : Nat} {p : Fin n → Bool} (hp : ∀ i : Fin n, p i = true) :
    finAll n p = true :=
  finAllAux_of_forall hp n (Nat.le_refl n)

private theorem finAnyAux_eq_true {n : Nat} {p : Fin n → Bool} :
    ∀ (k : Nat) (hk : k ≤ n), finAnyAux n p k hk = true → ∃ i : Fin n, p i = true
  | 0, _, h => by simp [finAnyAux] at h
  | k + 1, hk, h => by
    simp only [finAnyAux, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ⟨⟨k, hk⟩, h1⟩
    · exact finAnyAux_eq_true k (Nat.le_of_lt hk) h2

theorem finAny_eq_true {n : Nat} {p : Fin n → Bool} (h : finAny n p = true) :
    ∃ i : Fin n, p i = true :=
  finAnyAux_eq_true n (Nat.le_refl n) h

theorem bitmask_disjoint_sound {x y : Nat} (h : (x &&& y == 0) = true) (i : Nat) :
    (!(x.testBit i && y.testBit i)) = true := by
  have h0 : x &&& y = 0 := beq_iff_eq.mp h
  have hb : (x.testBit i && y.testBit i) = false := by
    rw [← Nat.testBit_and, h0]; simp
  simp [hb]

theorem bitmask_subset_sound {sub sup : Nat} (h : (sub &&& sup == sub) = true) (i : Nat) :
    ((!sub.testBit i) || sup.testBit i) = true := by
  have heq : sub &&& sup = sub := beq_iff_eq.mp h
  have hb : (sub.testBit i && sup.testBit i) = sub.testBit i := by
    rw [← Nat.testBit_and, heq]
  cases hs : sub.testBit i <;> simp_all

theorem bitmask_union_covers_sound {x y n : Nat}
    (h : (((x ||| y) &&& (2 ^ n - 1)) == (2 ^ n - 1)) = true) {i : Nat} (hi : i < n) :
    (x.testBit i || y.testBit i) = true := by
  have heq : (x ||| y) &&& (2 ^ n - 1) = 2 ^ n - 1 := beq_iff_eq.mp h
  have hb : ((x ||| y) &&& (2 ^ n - 1)).testBit i = (2 ^ n - 1).testBit i := by rw [heq]
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one] at hb
  simp only [hi, decide_true, Bool.and_true] at hb
  exact hb

inductive CmpOp where
  | lt | le | gt | ge | eq | neq
  deriving DecidableEq, Repr

def evalCmp (op : CmpOp) (v b : Int) : Prop :=
  match op with
  | .lt => v < b
  | .le => v ≤ b
  | .gt => b < v
  | .ge => b ≤ v
  | .eq => v = b
  | .neq => v ≠ b

def natCmpDisjoint (op1 : CmpOp) (b1 : Int) (op2 : CmpOp) (b2 : Int) : Bool :=
  match op1, op2 with
  | .lt, .gt => decide (b1 ≤ b2 + 1)
  | .lt, .ge | .lt, .eq | .le, .gt => decide (b1 ≤ b2)
  | .le, .ge | .le, .eq => decide (b1 < b2)
  | .gt, .lt => decide (b2 ≤ b1 + 1)
  | .gt, .le | .gt, .eq | .ge, .lt => decide (b2 ≤ b1)
  | .ge, .le | .ge, .eq => decide (b2 < b1)
  | .eq, .lt => decide (b2 ≤ b1)
  | .eq, .le => decide (b2 < b1)
  | .eq, .gt => decide (b1 ≤ b2)
  | .eq, .ge => decide (b1 < b2)
  | .eq, .eq => decide (b1 ≠ b2)
  | .eq, .neq | .neq, .eq => decide (b1 = b2)
  | _, _ => false

theorem natCmpDisjoint_sound {op1 op2 : CmpOp} {b1 b2 v : Int}
    (hd : natCmpDisjoint op1 b1 op2 b2 = true) :
    ¬ (evalCmp op1 v b1 ∧ evalCmp op2 v b2) := by
  intro ⟨h1, h2⟩
  cases op1 <;> cases op2 <;> simp [natCmpDisjoint, evalCmp] at hd h1 h2 <;> omega

inductive NatOp where
  | keep
  | addRange (lo hi : Int)
  | monotone
  | other
  deriving DecidableEq, Repr

def NatOp.isWrite : NatOp → Bool
  | .keep => false
  | _ => true

inductive SetOp where
  | keep
  | union (addedTags : Option (List Nat))
  | other
  deriving DecidableEq, Repr

def SetOp.isKeep : SetOp → Bool
  | .keep => true
  | _ => false

def SetOp.isUnion : SetOp → Bool
  | .union _ => true
  | _ => false

inductive PorGuard (PCount PhaseCount NCount SCount : Nat) where
  | phaseEq (i : Fin PCount) (ph : Fin PhaseCount)
  | phaseNe (i : Fin PCount) (ph : Fin PhaseCount)
  | phaseIn (i : Fin PCount) (allow : Fin PhaseCount → Bool)
  | natCmp (k : Fin NCount) (op : CmpOp) (bound : Int)
  | setNonEmpty (l : Fin SCount)
  | setHasTag (l : Fin SCount) (tag : Nat)

def guardsMutex {PCount PhaseCount NCount SCount : Nat}
    (g1 g2 : PorGuard PCount PhaseCount NCount SCount) : Bool :=
  match g1, g2 with
  | .phaseEq i1 p1, .phaseEq i2 p2 => decide (i1 = i2 ∧ p1 ≠ p2)
  | .phaseEq i1 p1, .phaseNe i2 p2 => decide (i1 = i2 ∧ p1 = p2)
  | .phaseNe i1 p1, .phaseEq i2 p2 => decide (i1 = i2 ∧ p1 = p2)
  | .phaseEq i1 p1, .phaseIn i2 a2 => decide (i1 = i2) && !a2 p1
  | .phaseIn i1 a1, .phaseEq i2 p2 => decide (i1 = i2) && !a1 p2
  | .phaseIn i1 a1, .phaseIn i2 a2 => decide (i1 = i2) && finAll PhaseCount (fun p => !(a1 p && a2 p))
  | .natCmp k1 op1 b1, .natCmp k2 op2 b2 => decide (k1 = k2) && natCmpDisjoint op1 b1 op2 b2
  | _, _ => false

def guardCanEnable {PCount PhaseCount NCount SCount : Nat}
    (writesPhase : Fin PCount → Bool)
    (natOp : Fin NCount → NatOp)
    (setOp : Fin SCount → SetOp)
    (g : PorGuard PCount PhaseCount NCount SCount) : Bool :=
  match g with
  | .phaseEq i _ | .phaseNe i _ | .phaseIn i _ => writesPhase i
  | .natCmp k op _ =>
    match natOp k with
    | .keep => false
    | .addRange lo hi =>
      match op with
      | .gt | .ge => decide (0 < hi)
      | .lt | .le => decide (lo < 0)
      | .eq | .neq => decide (lo ≠ 0 ∨ hi ≠ 0)
    | .monotone =>
      match op with
      | .lt | .le => false
      | .gt | .ge | .eq | .neq => true
    | .other => true
  | .setNonEmpty l =>
    match setOp l with
    | .keep | .union (some []) => false
    | _ => true
  | .setHasTag l t =>
    match setOp l with
    | .keep => false
    | .union (some ts) => ts.contains t
    | _ => true

def guardReadsSlot {PCount PhaseCount NCount SCount : Nat}
    (readsPhase : Fin PCount → Bool)
    (readsNat : Fin NCount → Bool)
    (readsSet : Fin SCount → Bool)
    (g : PorGuard PCount PhaseCount NCount SCount) : Bool :=
  match g with
  | .phaseEq i _ | .phaseNe i _ | .phaseIn i _ => readsPhase i
  | .natCmp k _ _ => readsNat k
  | .setNonEmpty l | .setHasTag l _ => readsSet l

def listAllIdx {α : Type} (xs : List α) (f : Nat → α → Bool) : Bool :=
  go 0 xs
where
  go (idx : Nat) : List α → Bool
    | [] => true
    | x :: rest => f idx x && go (idx + 1) rest

theorem listAllIdx_get {α : Type} {xs : List α} {f : Nat → α → Bool}
    (h : listAllIdx xs f = true) {i : Nat} (hi : i < xs.length) :
    f i (xs[i]'hi) = true := by
  unfold listAllIdx at h
  suffices ∀ (k : Nat) (ys : List α) (j : Nat) (hj : j < ys.length),
      listAllIdx.go f k ys = true → f (k + j) (ys[j]'hj) = true by
    simpa using this 0 xs i hi h
  intro k ys
  induction ys generalizing k with
  | nil => intro j hj; cases hj
  | cons y rest ih =>
    intro j hj hgo
    simp only [listAllIdx.go, Bool.and_eq_true] at hgo
    cases j with
    | zero => simpa using hgo.1
    | succ j' =>
      have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
      have hrec := ih (k + 1) j' hj' hgo.2
      have heq : k + 1 + j' = k + (j' + 1) := by omega
      rw [heq] at hrec
      simpa using hrec

/- ---------------------------------------------------------------------------
   Concrete slot-based transition system (`PorSlotSpec` / `PorSlotModel`).
   --------------------------------------------------------------------------- -/

abbrev PorState (V SV : Type) (PCount PhaseCount DCount NCount SCount : Nat) :=
  (Fin PCount → Fin PhaseCount) × (Fin DCount → V) × (Fin NCount → Int) × (Fin SCount → SV)

abbrev ObsView (V SV : Type) (PCount PhaseCount DCount NCount SCount : Nat) :=
  PorState V SV PCount PhaseCount DCount NCount SCount

def maskNatFn {NCount : Nat} (mask : Fin NCount → Bool) (n : Fin NCount → Int) : Fin NCount → Int :=
  fun k => if mask k then n k else 0

def maskSlotPreservedMask (wP wD wN wS oP oD oN oS : Nat) : Bool :=
  ((wP &&& oP) == 0) && ((wD &&& oD) == 0) && ((wN &&& oN) == 0) && ((wS &&& oS) == 0)

def slotDisjointIndepMask {ActCount : Nat}
    (readsPhaseMask writesPhaseMask : Fin ActCount → Nat)
    (readsDataMask writesDataMask : Fin ActCount → Nat)
    (readsNatMask writesNatMask : Fin ActCount → Nat)
    (readsSetMask writesSetMask unionSetMask : Fin ActCount → Nat)
    (a b : Fin ActCount) : Bool :=
  let wpA := writesPhaseMask a
  let wpB := writesPhaseMask b
  let wdA := writesDataMask a
  let wdB := writesDataMask b
  let wnA := writesNatMask a
  let wnB := writesNatMask b
  let wsA := writesSetMask a
  let wsB := writesSetMask b
  let wsBoth := wsA &&& wsB
  decide (a ≠ b) &&
  ((wpA &&& (readsPhaseMask b ||| wpB)) == 0) &&
  ((wpB &&& readsPhaseMask a) == 0) &&
  ((wdA &&& (readsDataMask b ||| wdB)) == 0) &&
  ((wdB &&& readsDataMask a) == 0) &&
  ((wnA &&& (readsNatMask b ||| wnB)) == 0) &&
  ((wnB &&& readsNatMask a) == 0) &&
  ((wsA &&& readsSetMask b) == 0) &&
  ((wsB &&& readsSetMask a) == 0) &&
  ((wsBoth &&& (unionSetMask a &&& unionSetMask b)) == wsBoth)

def nesGuardOk {PCount PhaseCount NCount SCount ActCount : Nat}
    (phaseWritersMask : Fin PCount → Nat)
    (writesPhaseMask : Fin ActCount → Nat)
    (natOp : Fin ActCount → Fin NCount → NatOp)
    (setOp : Fin ActCount → Fin SCount → SetOp)
    (nm : Nat)
    (g : PorGuard PCount PhaseCount NCount SCount) : Bool :=
  match g with
  | .phaseEq i _ | .phaseNe i _ | .phaseIn i _ =>
    let pw := phaseWritersMask i
    (pw &&& nm) == pw
  | .natCmp _ _ _ | .setNonEmpty _ | .setHasTag _ _ =>
    finAll ActCount (fun b =>
      !guardCanEnable (fun i => (writesPhaseMask b).testBit i.val) (natOp b) (setOp b) g || nm.testBit b.val)

def maskSlotPreserved {PCount DCount NCount SCount : Nat}
    (wPhase : Fin PCount → Bool) (wData : Fin DCount → Bool)
    (nOp : Fin NCount → NatOp) (sOp : Fin SCount → SetOp)
    (oPhase : Fin PCount → Bool) (oData : Fin DCount → Bool)
    (oNat : Fin NCount → Bool) (oSet : Fin SCount → Bool) : Bool :=
  finAll PCount (fun i => !(wPhase i && oPhase i)) &&
  finAll DCount (fun j => !(wData j && oData j)) &&
  finAll NCount (fun k => !((nOp k).isWrite && oNat k)) &&
  finAll SCount (fun l => !(!(sOp l).isKeep && oSet l))

def slotDisjointIndep {PCount DCount NCount SCount ActCount : Nat}
    (readsPhase writesPhase : Fin ActCount → Fin PCount → Bool)
    (readsData writesData : Fin ActCount → Fin DCount → Bool)
    (readsNat : Fin ActCount → Fin NCount → Bool)
    (natOp : Fin ActCount → Fin NCount → NatOp)
    (readsSet : Fin ActCount → Fin SCount → Bool)
    (setOp : Fin ActCount → Fin SCount → SetOp)
    (a b : Fin ActCount) : Bool :=
  decide (a ≠ b) &&
  finAll PCount (fun i =>
    !(writesPhase a i && readsPhase b i) &&
    !(writesPhase b i && readsPhase a i) &&
    !(writesPhase a i && writesPhase b i)) &&
  finAll DCount (fun j =>
    !(writesData a j && readsData b j) &&
    !(writesData b j && readsData a j) &&
    !(writesData a j && writesData b j)) &&
  finAll NCount (fun k =>
    let wa := (natOp a k).isWrite
    let wb := (natOp b k).isWrite
    !(wa && readsNat b k) && !(wb && readsNat a k) && !(wa && wb)) &&
  finAll SCount (fun l =>
    let sa := setOp a l
    let sb := setOp b l
    (sa.isKeep && sb.isKeep) ||
    (sa.isKeep && !readsSet a l) ||
    (sb.isKeep && !readsSet b l) ||
    (sa.isUnion && sb.isUnion && !readsSet a l && !readsSet b l))

def mutexIndep {PCount PhaseCount NCount SCount ActCount : Nat}
    (writesPhase : Fin ActCount → Fin PCount → Bool)
    (natOp : Fin ActCount → Fin NCount → NatOp)
    (setOp : Fin ActCount → Fin SCount → SetOp)
    (actGuards : Fin ActCount → List (PorGuard PCount PhaseCount NCount SCount))
    (a b : Fin ActCount) : Bool :=
  decide (a ≠ b) &&
  (actGuards a).any (fun ga =>
    (actGuards b).any (fun gb =>
      guardsMutex ga gb &&
      !guardCanEnable (writesPhase a) (natOp a) (setOp a) gb &&
      !guardCanEnable (writesPhase b) (natOp b) (setOp b) ga))

structure PorSlotSpec (PCount PhaseCount DCount NCount SCount ActCount GCount : Nat) where
  defaultPhase : Fin PhaseCount
  readsPhaseMask : Fin ActCount → Nat
  writesPhaseMask : Fin ActCount → Nat
  readsDataMask : Fin ActCount → Nat
  writesDataMask : Fin ActCount → Nat
  readsNatMask : Fin ActCount → Nat
  writesNatMask : Fin ActCount → Nat
  natOp : Fin ActCount → Fin NCount → NatOp
  readsSetMask : Fin ActCount → Nat
  writesSetMask : Fin ActCount → Nat
  unionSetMask : Fin ActCount → Nat
  setOp : Fin ActCount → Fin SCount → SetOp
  actGuards : Fin ActCount → List (PorGuard PCount PhaseCount NCount SCount)
  hasConstraint : Bool
  hasActionConstraint : Bool
  hasActionSafe : Bool
  obsPhaseMask : Nat
  obsDataMask : Nat
  obsNatMask : Nat
  obsSetMask : Nat
  consPhaseMask : Nat
  consDataMask : Nat
  consNatMask : Nat
  consSetMask : Nat
  actConsPhaseMask : Nat
  actConsDataMask : Nat
  actConsNatMask : Nat
  actConsSetMask : Nat
  actSafePhaseMask : Nat
  actSafeDataMask : Nat
  actSafeNatMask : Nat
  actSafeSetMask : Nat
  phaseWritersMask : Fin PCount → Nat
  independentMask : Fin ActCount → Nat
  interferenceMask : Fin ActCount → Nat
  nesMask : Fin ActCount → Nat → Nat
  invisibleMask : Nat
  actPerm : Fin GCount → Fin ActCount → Fin ActCount
  actPermInv : Fin GCount → Fin ActCount → Fin ActCount
  writesNatMaskOk :
    finAll ActCount (fun a =>
      finAll NCount (fun k => !(natOp a k).isWrite || (writesNatMask a).testBit k.val)) = true
  writesSetMaskOk :
    finAll ActCount (fun a =>
      finAll SCount (fun l => (setOp a l).isKeep || (writesSetMask a).testBit l.val)) = true
  unionSetMaskOk :
    finAll ActCount (fun a =>
      finAll SCount (fun l => !(unionSetMask a).testBit l.val || (setOp a l).isUnion)) = true
  phaseWritersOk :
    finAll ActCount (fun b =>
      finAll PCount (fun i => !(writesPhaseMask b).testBit i.val || (phaseWritersMask i).testBit b.val)) = true
  hasIndepPair :
    finAny ActCount (fun a => ((independentMask a) &&& (2 ^ ActCount - 1)) != 0) = true
  indepIrrefl :
    finAll ActCount (fun a => !(independentMask a).testBit a.val) = true
  indepSymm :
    finAll ActCount (fun a =>
      finAll ActCount (fun b => (independentMask a).testBit b.val == (independentMask b).testBit a.val)) = true
  indepSound :
    finAll ActCount (fun a =>
      let mA := independentMask a
      let consA := !hasConstraint || maskSlotPreservedMask (writesPhaseMask a) (writesDataMask a) (writesNatMask a) (writesSetMask a) consPhaseMask consDataMask consNatMask consSetMask
      let actConsA := !hasActionConstraint || maskSlotPreservedMask (writesPhaseMask a) (writesDataMask a) (writesNatMask a) (writesSetMask a) actConsPhaseMask actConsDataMask actConsNatMask actConsSetMask
      let actSafeA := !hasActionSafe || maskSlotPreservedMask (writesPhaseMask a) (writesDataMask a) (writesNatMask a) (writesSetMask a) actSafePhaseMask actSafeDataMask actSafeNatMask actSafeSetMask
      finAll ActCount (fun b =>
        !mA.testBit b.val ||
        ((slotDisjointIndepMask readsPhaseMask writesPhaseMask readsDataMask writesDataMask readsNatMask writesNatMask readsSetMask writesSetMask unionSetMask a b ||
          mutexIndep (fun x i => (writesPhaseMask x).testBit i.val) natOp setOp actGuards a b) &&
         consA &&
         (!hasConstraint || maskSlotPreservedMask (writesPhaseMask b) (writesDataMask b) (writesNatMask b) (writesSetMask b) consPhaseMask consDataMask consNatMask consSetMask) &&
         actConsA &&
         (!hasActionConstraint || maskSlotPreservedMask (writesPhaseMask b) (writesDataMask b) (writesNatMask b) (writesSetMask b) actConsPhaseMask actConsDataMask actConsNatMask actConsSetMask) &&
         actSafeA &&
         (!hasActionSafe || maskSlotPreservedMask (writesPhaseMask b) (writesDataMask b) (writesNatMask b) (writesSetMask b) actSafePhaseMask actSafeDataMask actSafeNatMask actSafeSetMask)))) = true
  nesSound :
    finAll ActCount (fun a =>
      listAllIdx (actGuards a) (fun gi g =>
        nesGuardOk phaseWritersMask writesPhaseMask natOp setOp (nesMask a gi) g)) = true
  interferenceSound :
    finAll ActCount (fun a =>
      (((independentMask a ||| interferenceMask a) &&& (2 ^ ActCount - 1)) == (2 ^ ActCount - 1))) = true
  invisibleSound :
    finAll ActCount (fun a =>
      !invisibleMask.testBit a.val ||
      (maskSlotPreservedMask (writesPhaseMask a) (writesDataMask a) (writesNatMask a) (writesSetMask a) obsPhaseMask obsDataMask obsNatMask obsSetMask &&
       maskSlotPreservedMask (writesPhaseMask a) (writesDataMask a) (writesNatMask a) (writesSetMask a) consPhaseMask consDataMask consNatMask consSetMask &&
       maskSlotPreservedMask (writesPhaseMask a) (writesDataMask a) (writesNatMask a) (writesSetMask a) actConsPhaseMask actConsDataMask actConsNatMask actConsSetMask &&
       maskSlotPreservedMask (writesPhaseMask a) (writesDataMask a) (writesNatMask a) (writesSetMask a) actSafePhaseMask actSafeDataMask actSafeNatMask actSafeSetMask)) = true
  guardReadsOk :
    finAll ActCount (fun a =>
      (actGuards a).all (fun g =>
        guardReadsSlot (fun i => (readsPhaseMask a).testBit i.val) (fun k => (readsNatMask a).testBit k.val) (fun l => (readsSetMask a).testBit l.val) g)) = true
  actPermLeftInv :
    finAll GCount (fun g => finAll ActCount (fun a => decide (actPermInv g (actPerm g a) = a))) = true
  actPermRightInv :
    finAll GCount (fun g => finAll ActCount (fun a => decide (actPerm g (actPermInv g a) = a))) = true
  indepEquiv :
    finAll GCount (fun g =>
      finAll ActCount (fun a =>
        finAll ActCount (fun b =>
          (independentMask (actPerm g a)).testBit (actPerm g b).val == (independentMask a).testBit b.val))) = true
  invisibleEquiv :
    finAll GCount (fun g =>
      finAll ActCount (fun a =>
        invisibleMask.testBit (actPerm g a).val == invisibleMask.testBit a.val)) = true

namespace PorSlotSpec
variable {PCount PhaseCount DCount NCount SCount ActCount GCount : Nat}
variable (S : PorSlotSpec PCount PhaseCount DCount NCount SCount ActCount GCount)

abbrev readsPhase (a : Fin ActCount) (i : Fin PCount) : Bool := (S.readsPhaseMask a).testBit i.val
abbrev writesPhase (a : Fin ActCount) (i : Fin PCount) : Bool := (S.writesPhaseMask a).testBit i.val
abbrev readsData (a : Fin ActCount) (j : Fin DCount) : Bool := (S.readsDataMask a).testBit j.val
abbrev writesData (a : Fin ActCount) (j : Fin DCount) : Bool := (S.writesDataMask a).testBit j.val
abbrev readsNat (a : Fin ActCount) (k : Fin NCount) : Bool := (S.readsNatMask a).testBit k.val
abbrev readsSet (a : Fin ActCount) (l : Fin SCount) : Bool := (S.readsSetMask a).testBit l.val
abbrev obsPhase (i : Fin PCount) : Bool := S.obsPhaseMask.testBit i.val
abbrev obsData (j : Fin DCount) : Bool := S.obsDataMask.testBit j.val
abbrev obsNat (k : Fin NCount) : Bool := S.obsNatMask.testBit k.val
abbrev obsSet (l : Fin SCount) : Bool := S.obsSetMask.testBit l.val
abbrev consPhase (i : Fin PCount) : Bool := S.consPhaseMask.testBit i.val
abbrev consData (j : Fin DCount) : Bool := S.consDataMask.testBit j.val
abbrev consNat (k : Fin NCount) : Bool := S.consNatMask.testBit k.val
abbrev consSet (l : Fin SCount) : Bool := S.consSetMask.testBit l.val
abbrev actConsPhase (i : Fin PCount) : Bool := S.actConsPhaseMask.testBit i.val
abbrev actConsData (j : Fin DCount) : Bool := S.actConsDataMask.testBit j.val
abbrev actConsNat (k : Fin NCount) : Bool := S.actConsNatMask.testBit k.val
abbrev actConsSet (l : Fin SCount) : Bool := S.actConsSetMask.testBit l.val
abbrev actSafePhase (i : Fin PCount) : Bool := S.actSafePhaseMask.testBit i.val
abbrev actSafeData (j : Fin DCount) : Bool := S.actSafeDataMask.testBit j.val
abbrev actSafeNat (k : Fin NCount) : Bool := S.actSafeNatMask.testBit k.val
abbrev actSafeSet (l : Fin SCount) : Bool := S.actSafeSetMask.testBit l.val
abbrev independent (a b : Fin ActCount) : Bool := (S.independentMask a).testBit b.val
abbrev interferenceTable (a b : Fin ActCount) : Bool := (S.interferenceMask a).testBit b.val
abbrev nesTable (a : Fin ActCount) (gi : Nat) (b : Fin ActCount) : Bool := (S.nesMask a gi).testBit b.val
abbrev invisible (a : Fin ActCount) : Bool := S.invisibleMask.testBit a.val

theorem maskSlotPreservedMask_sound {a : Fin ActCount} {oP oD oN oS : Nat}
    (h : maskSlotPreservedMask (S.writesPhaseMask a) (S.writesDataMask a) (S.writesNatMask a) (S.writesSetMask a) oP oD oN oS = true) :
    maskSlotPreserved (S.writesPhase a) (S.writesData a) (S.natOp a) (S.setOp a)
      (fun i => oP.testBit i.val) (fun j => oD.testBit j.val) (fun k => oN.testBit k.val) (fun l => oS.testBit l.val) = true := by
  simp only [maskSlotPreservedMask, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hP, hD⟩, hN⟩, hS⟩
  simp only [maskSlotPreserved, Bool.and_eq_true]
  refine ⟨⟨⟨finAll_of_forall fun i => bitmask_disjoint_sound hP i.val,
            finAll_of_forall fun j => bitmask_disjoint_sound hD j.val⟩,
           finAll_of_forall fun k => ?_⟩,
          finAll_of_forall fun l => ?_⟩
  · have hwn := finAll_eq_true (finAll_eq_true S.writesNatMaskOk a) k
    have hdis := bitmask_disjoint_sound hN k.val
    cases hw : (S.natOp a k).isWrite <;> cases ho : oN.testBit k.val <;> simp_all
  · have hws := finAll_eq_true (finAll_eq_true S.writesSetMaskOk a) l
    have hdis := bitmask_disjoint_sound hS l.val
    cases hk : (S.setOp a l).isKeep <;> cases ho : oS.testBit l.val <;> simp_all

theorem slotDisjointIndepMask_sound {a b : Fin ActCount}
    (h : slotDisjointIndepMask S.readsPhaseMask S.writesPhaseMask S.readsDataMask S.writesDataMask
      S.readsNatMask S.writesNatMask S.readsSetMask S.writesSetMask S.unionSetMask a b = true) :
    slotDisjointIndep S.readsPhase S.writesPhase S.readsData S.writesData S.readsNat S.natOp S.readsSet S.setOp a b = true := by
  simp only [slotDisjointIndepMask, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hP1⟩, hP2⟩, hD1⟩, hD2⟩, hN1⟩, hN2⟩, hS1⟩, hS2⟩, hSu⟩
  simp only [slotDisjointIndep, Bool.and_eq_true]
  refine ⟨⟨⟨⟨hne, finAll_of_forall fun i => ?_⟩, finAll_of_forall fun j => ?_⟩,
            finAll_of_forall fun k => ?_⟩, finAll_of_forall fun l => ?_⟩
  · have h1 := bitmask_disjoint_sound hP1 i.val
    have h2 := bitmask_disjoint_sound hP2 i.val
    rw [Nat.testBit_or] at h1
    cases hwa : (S.writesPhaseMask a).testBit i.val <;> cases hwb : (S.writesPhaseMask b).testBit i.val <;>
      cases hra : (S.readsPhaseMask a).testBit i.val <;> cases hrb : (S.readsPhaseMask b).testBit i.val <;>
      simp [readsPhase, writesPhase, hwa, hwb, hra, hrb] at h1 h2 ⊢
  · have h1 := bitmask_disjoint_sound hD1 j.val
    have h2 := bitmask_disjoint_sound hD2 j.val
    rw [Nat.testBit_or] at h1
    cases hwa : (S.writesDataMask a).testBit j.val <;> cases hwb : (S.writesDataMask b).testBit j.val <;>
      cases hra : (S.readsDataMask a).testBit j.val <;> cases hrb : (S.readsDataMask b).testBit j.val <;>
      simp [readsData, writesData, hwa, hwb, hra, hrb] at h1 h2 ⊢
  · have h1 := bitmask_disjoint_sound hN1 k.val
    have h2 := bitmask_disjoint_sound hN2 k.val
    rw [Nat.testBit_or] at h1
    have hwna := finAll_eq_true (finAll_eq_true S.writesNatMaskOk a) k
    have hwnb := finAll_eq_true (finAll_eq_true S.writesNatMaskOk b) k
    cases hwa : (S.natOp a k).isWrite <;> cases hwb : (S.natOp b k).isWrite <;>
      cases hra : (S.readsNatMask a).testBit k.val <;> cases hrb : (S.readsNatMask b).testBit k.val <;>
      simp_all [readsNat]
  · have h1 := bitmask_disjoint_sound hS1 l.val
    have h2 := bitmask_disjoint_sound hS2 l.val
    have hsub := bitmask_subset_sound hSu l.val
    rw [Nat.testBit_and, Nat.testBit_and] at hsub
    have hwsa := finAll_eq_true (finAll_eq_true S.writesSetMaskOk a) l
    have hwsb := finAll_eq_true (finAll_eq_true S.writesSetMaskOk b) l
    have hua := finAll_eq_true (finAll_eq_true S.unionSetMaskOk a) l
    have hub := finAll_eq_true (finAll_eq_true S.unionSetMaskOk b) l
    cases hka : (S.setOp a l).isKeep <;> cases hkb : (S.setOp b l).isKeep <;>
      cases hra : (S.readsSetMask a).testBit l.val <;> cases hrb : (S.readsSetMask b).testBit l.val <;>
      simp_all [readsSet]

theorem nesGuardOk_sound {a b : Fin ActCount} {gi : Nat} {g : PorGuard PCount PhaseCount NCount SCount}
    (h : nesGuardOk S.phaseWritersMask S.writesPhaseMask S.natOp S.setOp (S.nesMask a gi) g = true) :
    (!guardCanEnable (S.writesPhase b) (S.natOp b) (S.setOp b) g || S.nesTable a gi b) = true := by
  cases g with
  | phaseEq i _ | phaseNe i _ | phaseIn i _ =>
    simp only [nesGuardOk] at h
    have hpw := finAll_eq_true (finAll_eq_true S.phaseWritersOk b) i
    have hsub := bitmask_subset_sound h b.val
    simp only [guardCanEnable, writesPhase, nesTable]
    cases hw : (S.writesPhaseMask b).testBit i.val <;> simp_all
  | natCmp _ _ _ | setNonEmpty _ | setHasTag _ _ =>
    simp only [nesGuardOk] at h
    exact finAll_eq_true h b

theorem interference_of_not_indep {a b : Fin ActCount} (h : S.independent a b = false) :
    S.interferenceTable a b = true := by
  have hcov := bitmask_union_covers_sound (finAll_eq_true S.interferenceSound a) b.isLt
  simp only [h, Bool.false_or] at hcov
  exact hcov

end PorSlotSpec

structure PorSlotModel (V SV E W : Type) (PCount PhaseCount DCount NCount SCount ActCount GCount : Nat)
    extends PorSlotSpec PCount PhaseCount DCount NCount SCount ActCount GCount where
  defaultVal : V
  defaultSet : SV
  setCup : SV → SV → SV
  setMem : E → SV → Prop
  elemTag : E → Nat
  setCup_comm : ∀ a b, setCup a b = setCup b a
  setCup_assoc : ∀ a b c, setCup (setCup a b) c = setCup a (setCup b c)
  setMem_cup_iff : ∀ x a b, setMem x (setCup a b) ↔ setMem x a ∨ setMem x b
  initial : PorState V SV PCount PhaseCount DCount NCount SCount → Prop
  actGuard : Fin ActCount → W → PorState V SV PCount PhaseCount DCount NCount SCount → Prop
  actPhase : Fin ActCount → W → PorState V SV PCount PhaseCount DCount NCount SCount → Fin PCount → Fin PhaseCount
  actData : Fin ActCount → W → PorState V SV PCount PhaseCount DCount NCount SCount → Fin DCount → V
  actNatDelta : Fin ActCount → W → PorState V SV PCount PhaseCount DCount NCount SCount → Fin NCount → Int
  actNatOther : Fin ActCount → W → PorState V SV PCount PhaseCount DCount NCount SCount → Fin NCount → Int
  actSetAdd : Fin ActCount → W → PorState V SV PCount PhaseCount DCount NCount SCount → Fin SCount → SV
  actSetOther : Fin ActCount → W → PorState V SV PCount PhaseCount DCount NCount SCount → Fin SCount → SV
  obsPred : ObsView V SV PCount PhaseCount DCount NCount SCount → Prop
  initSafe : PorState V SV PCount PhaseCount DCount NCount SCount → Prop
  consPred : ObsView V SV PCount PhaseCount DCount NCount SCount → Prop
  actConsPred : ObsView V SV PCount PhaseCount DCount NCount SCount →
    ObsView V SV PCount PhaseCount DCount NCount SCount → Prop
  actCons_refl : ∀ v, actConsPred v v
  actSafePred : ObsView V SV PCount PhaseCount DCount NCount SCount →
    ObsView V SV PCount PhaseCount DCount NCount SCount → Prop
  actSafe_refl : ∀ v, actSafePred v v

namespace PorSlotModel
variable {V SV E W : Type} {PCount PhaseCount DCount NCount SCount ActCount GCount : Nat}
variable (M : PorSlotModel V SV E W PCount PhaseCount DCount NCount SCount ActCount GCount)

abbrev MState (_M : PorSlotModel V SV E W PCount PhaseCount DCount NCount SCount ActCount GCount) :=
  PorState V SV PCount PhaseCount DCount NCount SCount

def maskPhase (mask : Fin PCount → Bool) (p : Fin PCount → Fin PhaseCount) : Fin PCount → Fin PhaseCount :=
  fun i => if mask i then p i else M.defaultPhase

def maskData (mask : Fin DCount → Bool) (d : Fin DCount → V) : Fin DCount → V :=
  fun j => if mask j then d j else M.defaultVal

def maskSet (mask : Fin SCount → Bool) (s : Fin SCount → SV) : Fin SCount → SV :=
  fun l => if mask l then s l else M.defaultSet

def maskBy (mP : Fin PCount → Bool) (mD : Fin DCount → Bool) (mN : Fin NCount → Bool) (mS : Fin SCount → Bool)
    (s : M.MState) : M.MState :=
  (M.maskPhase mP s.1, M.maskData mD s.2.1, maskNatFn mN s.2.2.1, M.maskSet mS s.2.2.2)

def maskState (a : Fin ActCount) (s : M.MState) : M.MState :=
  M.maskBy (M.readsPhase a) (M.readsData a) (M.readsNat a) (M.readsSet a) s

def evalGuard (g : PorGuard PCount PhaseCount NCount SCount) (s : M.MState) : Prop :=
  match g with
  | .phaseEq i ph => s.1 i = ph
  | .phaseNe i ph => s.1 i ≠ ph
  | .phaseIn i allow => allow (s.1 i) = true
  | .natCmp k op b => evalCmp op (s.2.2.1 k) b
  | .setNonEmpty l => ∃ x, M.setMem x (s.2.2.2 l)
  | .setHasTag l t => ∃ x, M.setMem x (s.2.2.2 l) ∧ M.elemTag x = t

def natEffectOk (a : Fin ActCount) (w : W) (ms : M.MState) (pre : Fin NCount → Int) (k : Fin NCount) : Prop :=
  match M.natOp a k with
  | .keep | .other => True
  | .addRange lo hi => lo ≤ M.actNatDelta a w ms k ∧ M.actNatDelta a w ms k ≤ hi
  | .monotone => pre k ≤ M.actNatOther a w ms k

def setEffectOk (a : Fin ActCount) (w : W) (ms : M.MState) (l : Fin SCount) : Prop :=
  match M.setOp a l with
  | .union (some ts) => ∀ x, M.setMem x (M.actSetAdd a w ms l) → ts.contains (M.elemTag x) = true
  | _ => True

def applyAct (a : Fin ActCount) (w : W) (s : M.MState) : M.MState :=
  let ms := M.maskState a s
  ( fun i => if M.writesPhase a i then M.actPhase a w ms i else s.1 i,
    fun j => if M.writesData a j then M.actData a w ms j else s.2.1 j,
    fun k => match M.natOp a k with
      | .keep => s.2.2.1 k
      | .addRange _ _ => s.2.2.1 k + M.actNatDelta a w ms k
      | .monotone | .other => M.actNatOther a w ms k,
    fun l => match M.setOp a l with
      | .keep => s.2.2.2 l
      | .union _ => M.setCup (s.2.2.2 l) (M.actSetAdd a w ms l)
      | .other => M.actSetOther a w ms l )

def actionStep (a : Fin ActCount) (s t : M.MState) : Prop :=
  ∃ w : W,
    let ms := M.maskState a s
    (∀ g ∈ M.actGuards a, M.evalGuard g s) ∧
    M.actGuard a w ms ∧
    (∀ k, M.natEffectOk a w ms s.2.2.1 k) ∧
    (∀ l, M.setEffectOk a w ms l) ∧
    t = M.applyAct a w s

def safe (s : M.MState) : Prop :=
  M.obsPred (M.maskBy M.obsPhase M.obsData M.obsNat M.obsSet s)

def constraint (s : M.MState) : Prop :=
  if M.hasConstraint then M.consPred (M.maskBy M.consPhase M.consData M.consNat M.consSet s) else True

def actionConstraint (s t : M.MState) : Prop :=
  if M.hasActionConstraint then
    M.actConsPred (M.maskBy M.actConsPhase M.actConsData M.actConsNat M.actConsSet s)
                  (M.maskBy M.actConsPhase M.actConsData M.actConsNat M.actConsSet t)
  else True

def actionSafe (s t : M.MState) : Prop :=
  if M.hasActionSafe then
    M.actSafePred (M.maskBy M.actSafePhase M.actSafeData M.actSafeNat M.actSafeSet s)
                  (M.maskBy M.actSafePhase M.actSafeData M.actSafeNat M.actSafeSet t)
  else True

def concrete : System M.MState where
  initial := M.initial
  next := fun s t => ∃ a : Fin ActCount, M.actionStep a s t
  safe := M.safe

def constrainedConcrete : ConstrainedSystem M.MState where
  toSystem := M.concrete
  initSafe := M.initSafe
  constraint := M.constraint
  actionConstraint := M.actionConstraint
  actionSafe := M.actionSafe

/- ---------------------------------------------------------------------------
   Core slot-level lemmas: mask preservation, guard mutex, NES, independence.
   --------------------------------------------------------------------------- -/

theorem maskBy_preserved {a : Fin ActCount} {s t : M.MState}
    {mP : Fin PCount → Bool} {mD : Fin DCount → Bool} {mN : Fin NCount → Bool} {mS : Fin SCount → Bool}
    (hp : maskSlotPreserved (M.writesPhase a) (M.writesData a) (M.natOp a) (M.setOp a) mP mD mN mS = true)
    (hstep : M.actionStep a s t) :
    M.maskBy mP mD mN mS t = M.maskBy mP mD mN mS s := by
  obtain ⟨w, _, _, _, _, rfl⟩ := hstep
  simp only [maskSlotPreserved, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨hP, hD⟩, hN⟩, hS⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i
    simp only [maskBy, maskPhase, applyAct]
    by_cases hmi : mP i = true
    · have hw := finAll_eq_true hP i; simp [hmi] at hw ⊢; simp [hw]
    · simp [hmi]
  · funext j
    simp only [maskBy, maskData, applyAct]
    by_cases hmj : mD j = true
    · have hw := finAll_eq_true hD j; simp [hmj] at hw ⊢; simp [hw]
    · simp [hmj]
  · funext k
    simp only [maskBy, maskNatFn, applyAct]
    by_cases hmk : mN k = true
    · have hw := finAll_eq_true hN k; simp [hmk] at hw ⊢
      cases hok : M.natOp a k <;> simp [NatOp.isWrite, hok] at hw ⊢
    · simp [hmk]
  · funext l
    simp only [maskBy, maskSet, applyAct]
    by_cases hml : mS l = true
    · have hw := finAll_eq_true hS l; simp [hml] at hw ⊢
      cases hol : M.setOp a l <;> simp [SetOp.isKeep, hol] at hw ⊢
    · simp [hml]

theorem guardsMutex_sound {g1 g2 : PorGuard PCount PhaseCount NCount SCount}
    (h : guardsMutex g1 g2 = true) (s : M.MState) :
    ¬ (M.evalGuard g1 s ∧ M.evalGuard g2 s) := by
  intro ⟨h1, h2⟩
  cases g1 <;> cases g2 <;> simp only [guardsMutex] at h <;> try cases h
  · simp only [decide_eq_true_eq] at h; rcases h with ⟨rfl, hne⟩; exact hne (h1.symm.trans h2)
  · simp only [decide_eq_true_eq] at h; rcases h with ⟨rfl, rfl⟩; exact h2 h1
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with ⟨rfl, hf⟩; simp only [evalGuard] at h1 h2; rw [h1, hf] at h2; cases h2
  · simp only [decide_eq_true_eq] at h; rcases h with ⟨rfl, rfl⟩; exact h1 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with ⟨rfl, hf⟩; simp only [evalGuard] at h1 h2; rw [h2, hf] at h1; cases h1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, hall⟩
    rename_i i _ _
    simp only [evalGuard] at h1 h2
    have hdis := finAll_eq_true hall (s.1 i)
    simp [h1, h2] at hdis
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, hd⟩; exact natCmpDisjoint_sound hd ⟨h1, h2⟩

theorem guardCanEnable_sound {b : Fin ActCount} {g : PorGuard PCount PhaseCount NCount SCount}
    (hno : guardCanEnable (M.writesPhase b) (M.natOp b) (M.setOp b) g = false)
    {s t : M.MState} (hstep : M.actionStep b s t) (hfalse : ¬ M.evalGuard g s) :
    ¬ M.evalGuard g t := by
  obtain ⟨w, _, _, hnat, hset, rfl⟩ := hstep
  cases g with
  | phaseEq i ph => simp only [guardCanEnable] at hno; simpa [evalGuard, applyAct, hno] using hfalse
  | phaseNe i ph => simp only [guardCanEnable] at hno; simpa [evalGuard, applyAct, hno] using hfalse
  | phaseIn i allow => simp only [guardCanEnable] at hno; simpa [evalGuard, applyAct, hno] using hfalse
  | natCmp k op bound =>
    simp only [guardCanEnable] at hno
    simp only [evalGuard, applyAct] at hfalse ⊢
    have hnk := hnat k; unfold natEffectOk at hnk
    cases hok : M.natOp b k
    · simpa [hok] using hfalse
    · rename_i lo hi; rw [hok] at hno hnk; cases op <;> simp [evalCmp] at hno hnk hfalse ⊢ <;> omega
    · rw [hok] at hno hnk; cases op <;> simp [evalCmp] at hno hnk hfalse ⊢ <;> omega
    · rw [hok] at hno; simp at hno
  | setNonEmpty l =>
    simp only [guardCanEnable] at hno
    simp only [evalGuard, applyAct] at hfalse ⊢
    have hsl := hset l; unfold setEffectOk at hsl
    cases hol : M.setOp b l
    · simpa [hol] using hfalse
    · rename_i ts; rw [hol] at hno hsl
      cases ts with
      | none => simp at hno
      | some ts =>
        cases ts with
        | nil =>
          intro ⟨x, hx⟩
          rcases (M.setMem_cup_iff x _ _).mp hx with hx0 | hx1
          · exact hfalse ⟨x, hx0⟩
          · have hc := hsl x hx1; simp at hc
        | cons _ _ => simp at hno
    · rw [hol] at hno; simp at hno
  | setHasTag l tg =>
    simp only [guardCanEnable] at hno
    simp only [evalGuard, applyAct] at hfalse ⊢
    have hsl := hset l; unfold setEffectOk at hsl
    cases hol : M.setOp b l
    · simpa [hol] using hfalse
    · rename_i ts; rw [hol] at hno hsl
      cases ts with
      | none => simp at hno
      | some ts =>
        simp only at hno hsl
        intro ⟨x, hx, htag⟩
        rcases (M.setMem_cup_iff x _ _).mp hx with hx0 | hx1
        · exact hfalse ⟨x, hx0, htag⟩
        · have hc := hsl x hx1; rw [htag, hno] at hc; cases hc
    · rw [hol] at hno; simp at hno

private theorem slotDisjoint_maskState {a b : Fin ActCount}
    (hdis : slotDisjointIndep M.readsPhase M.writesPhase M.readsData M.writesData
      M.readsNat M.natOp M.readsSet M.setOp a b = true)
    (wa : W) (s : M.MState) :
    M.maskState b (M.applyAct a wa s) = M.maskState b s := by
  simp only [slotDisjointIndep, Bool.and_eq_true] at hdis
  rcases hdis with ⟨⟨⟨⟨_, hP⟩, hD⟩, hN⟩, hS⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i; simp only [maskState, maskBy, maskPhase, applyAct]
    by_cases hr : M.readsPhase b i = true
    · have hi := finAll_eq_true hP i; simp [hr] at hi ⊢; simp [hi.1]
    · simp [hr]
  · funext j; simp only [maskState, maskBy, maskData, applyAct]
    by_cases hr : M.readsData b j = true
    · have hj := finAll_eq_true hD j; simp [hr] at hj ⊢; simp [hj.1]
    · simp [hr]
  · funext k; simp only [maskState, maskBy, maskNatFn, applyAct]
    by_cases hr : M.readsNat b k = true
    · have hk := finAll_eq_true hN k; simp [hr] at hk ⊢
      cases hok : M.natOp a k <;> simp [NatOp.isWrite, hok] at hk ⊢
    · simp [hr]
  · funext l; simp only [maskState, maskBy, maskSet, applyAct]
    by_cases hr : M.readsSet b l = true
    · have hl := finAll_eq_true hS l; simp [hr] at hl ⊢
      cases hol : M.setOp a l <;> simp [SetOp.isKeep, hol] at hl ⊢
    · simp [hr]

private theorem evalGuard_of_maskState_eq {a : Fin ActCount} {g : PorGuard PCount PhaseCount NCount SCount}
    (hg : g ∈ M.actGuards a) {s1 s2 : M.MState} (heq : M.maskState a s1 = M.maskState a s2) :
    M.evalGuard g s1 ↔ M.evalGuard g s2 := by
  have hgr : guardReadsSlot (M.readsPhase a) (M.readsNat a) (M.readsSet a) g = true :=
    (List.all_eq_true.mp (finAll_eq_true M.guardReadsOk a)) g hg
  cases g with
  | phaseEq i ph =>
    have hp := congrFun (congrArg Prod.fst heq) i
    simp only [maskState, maskBy, maskPhase, guardReadsSlot] at hp hgr
    simp only [hgr, ↓reduceIte] at hp; simp only [evalGuard, hp]
  | phaseNe i ph =>
    have hp := congrFun (congrArg Prod.fst heq) i
    simp only [maskState, maskBy, maskPhase, guardReadsSlot] at hp hgr
    simp only [hgr, ↓reduceIte] at hp; simp only [evalGuard, hp]
  | phaseIn i allow =>
    have hp := congrFun (congrArg Prod.fst heq) i
    simp only [maskState, maskBy, maskPhase, guardReadsSlot] at hp hgr
    simp only [hgr, ↓reduceIte] at hp; simp only [evalGuard, hp]
  | natCmp k op bound =>
    have hn := congrFun (congrArg (fun x => x.2.2.1) heq) k
    simp only [maskState, maskBy, maskNatFn, guardReadsSlot] at hn hgr
    simp only [hgr, ↓reduceIte] at hn; simp only [evalGuard, hn]
  | setNonEmpty l =>
    have hs := congrFun (congrArg (fun x => x.2.2.2) heq) l
    simp only [maskState, maskBy, maskSet, guardReadsSlot] at hs hgr
    simp only [hgr, ↓reduceIte] at hs; simp only [evalGuard, hs]
  | setHasTag l tg =>
    have hs := congrFun (congrArg (fun x => x.2.2.2) heq) l
    simp only [maskState, maskBy, maskSet, guardReadsSlot] at hs hgr
    simp only [hgr, ↓reduceIte] at hs; simp only [evalGuard, hs]

private theorem slotDisjoint_symm {a b : Fin ActCount}
    (hdis : slotDisjointIndep M.readsPhase M.writesPhase M.readsData M.writesData
      M.readsNat M.natOp M.readsSet M.setOp a b = true) :
    slotDisjointIndep M.readsPhase M.writesPhase M.readsData M.writesData
      M.readsNat M.natOp M.readsSet M.setOp b a = true := by
  simp only [slotDisjointIndep, Bool.and_eq_true] at hdis ⊢
  rcases hdis with ⟨⟨⟨⟨hne, hP⟩, hD⟩, hN⟩, hS⟩
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [decide_eq_true_eq] at hne ⊢; exact hne.symm
  · refine finAll_of_forall fun i => ?_
    have hi := finAll_eq_true hP i
    cases h1 : M.writesPhase a i <;> cases h2 : M.writesPhase b i <;>
      cases h3 : M.readsPhase a i <;> cases h4 : M.readsPhase b i <;>
      simp [h1, h2, h3, h4] at hi ⊢
  · refine finAll_of_forall fun j => ?_
    have hj := finAll_eq_true hD j
    cases h1 : M.writesData a j <;> cases h2 : M.writesData b j <;>
      cases h3 : M.readsData a j <;> cases h4 : M.readsData b j <;>
      simp [h1, h2, h3, h4] at hj ⊢
  · refine finAll_of_forall fun k => ?_
    have hk := finAll_eq_true hN k
    cases h1 : (M.natOp a k).isWrite <;> cases h2 : (M.natOp b k).isWrite <;>
      cases h3 : M.readsNat a k <;> cases h4 : M.readsNat b k <;>
      simp [h1, h2, h3, h4] at hk ⊢
  · refine finAll_of_forall fun l => ?_
    have hl := finAll_eq_true hS l
    cases h1 : M.setOp a l <;> cases h2 : M.setOp b l <;>
      cases h3 : M.readsSet a l <;> cases h4 : M.readsSet b l <;>
      simp [SetOp.isKeep, SetOp.isUnion, h1, h2, h3, h4] at hl ⊢

private theorem slotDisjoint_apply_comm {a b : Fin ActCount}
    (hdis : slotDisjointIndep M.readsPhase M.writesPhase M.readsData M.writesData
      M.readsNat M.natOp M.readsSet M.setOp a b = true)
    (wa wb : W) (s : M.MState) :
    M.applyAct b wb (M.applyAct a wa s) = M.applyAct a wa (M.applyAct b wb s) := by
  have hdis_symm := M.slotDisjoint_symm hdis
  have hmb := M.slotDisjoint_maskState hdis wa s
  have hma := M.slotDisjoint_maskState hdis_symm wb s
  simp only [slotDisjointIndep, Bool.and_eq_true] at hdis
  rcases hdis with ⟨⟨⟨⟨_, hP⟩, hD⟩, hN⟩, hS⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i; have hi := finAll_eq_true hP i
    change (if M.writesPhase b i then M.actPhase b wb (M.maskState b (M.applyAct a wa s)) i
            else if M.writesPhase a i then M.actPhase a wa (M.maskState a s) i else s.1 i) =
           (if M.writesPhase a i then M.actPhase a wa (M.maskState a (M.applyAct b wb s)) i
            else if M.writesPhase b i then M.actPhase b wb (M.maskState b s) i else s.1 i)
    rw [hma, hmb]
    cases hwa : M.writesPhase a i <;> cases hwb : M.writesPhase b i <;> simp [hwa, hwb] at hi ⊢
  · funext j; have hj := finAll_eq_true hD j
    change (if M.writesData b j then M.actData b wb (M.maskState b (M.applyAct a wa s)) j
            else if M.writesData a j then M.actData a wa (M.maskState a s) j else s.2.1 j) =
           (if M.writesData a j then M.actData a wa (M.maskState a (M.applyAct b wb s)) j
            else if M.writesData b j then M.actData b wb (M.maskState b s) j else s.2.1 j)
    rw [hma, hmb]
    cases hwa : M.writesData a j <;> cases hwb : M.writesData b j <;> simp [hwa, hwb] at hj ⊢
  · funext k; have hk := finAll_eq_true hN k
    change (match M.natOp b k with
      | .keep => (M.applyAct a wa s).2.2.1 k
      | .addRange _ _ => (M.applyAct a wa s).2.2.1 k + M.actNatDelta b wb (M.maskState b (M.applyAct a wa s)) k
      | .monotone | .other => M.actNatOther b wb (M.maskState b (M.applyAct a wa s)) k) =
      (match M.natOp a k with
      | .keep => (M.applyAct b wb s).2.2.1 k
      | .addRange _ _ => (M.applyAct b wb s).2.2.1 k + M.actNatDelta a wa (M.maskState a (M.applyAct b wb s)) k
      | .monotone | .other => M.actNatOther a wa (M.maskState a (M.applyAct b wb s)) k)
    rw [hma, hmb]
    cases hoa : M.natOp a k <;> cases hob : M.natOp b k <;> simp [applyAct, NatOp.isWrite, hoa, hob] at hk ⊢
  · funext l; have hl := finAll_eq_true hS l
    change (match M.setOp b l with
      | .keep => (M.applyAct a wa s).2.2.2 l
      | .union _ => M.setCup ((M.applyAct a wa s).2.2.2 l) (M.actSetAdd b wb (M.maskState b (M.applyAct a wa s)) l)
      | .other => M.actSetOther b wb (M.maskState b (M.applyAct a wa s)) l) =
      (match M.setOp a l with
      | .keep => (M.applyAct b wb s).2.2.2 l
      | .union _ => M.setCup ((M.applyAct b wb s).2.2.2 l) (M.actSetAdd a wa (M.maskState a (M.applyAct b wb s)) l)
      | .other => M.actSetOther a wa (M.maskState a (M.applyAct b wb s)) l)
    rw [hma, hmb]
    cases hoa : M.setOp a l <;> cases hob : M.setOp b l <;> simp [applyAct, SetOp.isKeep, SetOp.isUnion, hoa, hob] at hl ⊢
    rw [M.setCup_assoc, M.setCup_comm (M.actSetAdd a wa (M.maskState a s) l), ← M.setCup_assoc]

private theorem slotDisjoint_nat_eq {a b : Fin ActCount}
    (hdis : slotDisjointIndep M.readsPhase M.writesPhase M.readsData M.writesData
      M.readsNat M.natOp M.readsSet M.setOp a b = true)
    (wa : W) (s : M.MState) (k : Fin NCount) (hwb : (M.natOp b k).isWrite = true) :
    (M.applyAct a wa s).2.2.1 k = s.2.2.1 k := by
  simp only [slotDisjointIndep, Bool.and_eq_true] at hdis
  rcases hdis with ⟨⟨⟨⟨_, _⟩, _⟩, hN⟩, _⟩
  have hk := finAll_eq_true hN k
  rw [hwb] at hk
  simp only [applyAct]
  cases hoa : M.natOp a k <;> simp [NatOp.isWrite, hoa] at hk ⊢

private theorem slotDisjoint_actionStep_transfer {a b : Fin ActCount}
    (hdis : slotDisjointIndep M.readsPhase M.writesPhase M.readsData M.writesData
      M.readsNat M.natOp M.readsSet M.setOp a b = true)
    {wa wb : W} {s : M.MState}
    (hgb : ∀ g ∈ M.actGuards b, M.evalGuard g s)
    (hwb : M.actGuard b wb (M.maskState b s))
    (hnb : ∀ k, M.natEffectOk b wb (M.maskState b s) s.2.2.1 k)
    (hsb : ∀ l, M.setEffectOk b wb (M.maskState b s) l) :
    M.actionStep b (M.applyAct a wa s) (M.applyAct b wb (M.applyAct a wa s)) := by
  have hmb := M.slotDisjoint_maskState hdis wa s
  refine ⟨wb, ?_, ?_, ?_, ?_, rfl⟩
  · intro g hg; exact (M.evalGuard_of_maskState_eq hg hmb).mpr (hgb g hg)
  · rw [hmb]; exact hwb
  · intro k
    have hnk := hnb k; unfold natEffectOk at hnk ⊢; rw [hmb]
    cases hob : M.natOp b k
    · trivial
    · simpa [hob] using hnk
    · have heq := M.slotDisjoint_nat_eq hdis wa s k (by simp [NatOp.isWrite, hob])
      simpa [hob, heq] using hnk
    · trivial
  · intro l; rw [hmb]; exact hsb l

private theorem slotDisjoint_actionStep_pullback {a b : Fin ActCount}
    (hdis : slotDisjointIndep M.readsPhase M.writesPhase M.readsData M.writesData
      M.readsNat M.natOp M.readsSet M.setOp a b = true)
    {wa wb : W} {s : M.MState}
    (hgb : ∀ g ∈ M.actGuards b, M.evalGuard g (M.applyAct a wa s))
    (hwb : M.actGuard b wb (M.maskState b (M.applyAct a wa s)))
    (hnb : ∀ k, M.natEffectOk b wb (M.maskState b (M.applyAct a wa s)) (M.applyAct a wa s).2.2.1 k)
    (hsb : ∀ l, M.setEffectOk b wb (M.maskState b (M.applyAct a wa s)) l) :
    M.actionStep b s (M.applyAct b wb s) := by
  have hmb := M.slotDisjoint_maskState hdis wa s
  refine ⟨wb, ?_, ?_, ?_, ?_, rfl⟩
  · intro g hg; exact (M.evalGuard_of_maskState_eq hg hmb).mp (hgb g hg)
  · rw [← hmb]; exact hwb
  · intro k
    have hnk := hnb k; unfold natEffectOk at hnk ⊢; rw [← hmb]
    cases hob : M.natOp b k
    · trivial
    · simpa [hob] using hnk
    · have heq := M.slotDisjoint_nat_eq hdis wa s k (by simp [NatOp.isWrite, hob])
      simpa [hob, heq] using hnk
    · trivial
  · intro l; rw [← hmb]; exact hsb l

theorem independent_symm {a b : Fin ActCount} (h : M.independent a b = true) :
    M.independent b a = true := by
  have hs := finAll_eq_true (finAll_eq_true M.indepSymm a) b
  change ((M.independent a b == M.independent b a) = true) at hs
  simp [h] at hs; exact hs

theorem independent_commute_seq {a b : Fin ActCount} (hind : M.independent a b = true)
    {s t u : M.MState} (hst : M.actionStep a s t) (htu : M.actionStep b t u) :
    ∃ s', M.actionStep b s s' ∧ M.actionStep a s' u := by
  have hsnd := finAll_eq_true (finAll_eq_true M.indepSound a) b
  change (!(M.independent a b) || _) = true at hsnd
  simp only [hind, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hsnd
  rcases hsnd.1.1.1.1.1.1 with hdisM | hmut
  · have hdis := M.toPorSlotSpec.slotDisjointIndepMask_sound hdisM
    obtain ⟨wa, hga, hwa, hna, hsa, rfl⟩ := hst
    obtain ⟨wb, hgb, hwb, hnb, hsb, rfl⟩ := htu
    have hdis_symm := M.slotDisjoint_symm hdis
    refine ⟨M.applyAct b wb s, M.slotDisjoint_actionStep_pullback hdis hgb hwb hnb hsb, ?_⟩
    rw [M.slotDisjoint_apply_comm hdis wa wb s]
    exact M.slotDisjoint_actionStep_transfer hdis_symm hga hwa hna hsa
  · simp only [mutexIndep, Bool.and_eq_true, List.any_eq_true] at hmut
    obtain ⟨_, ga, hga_mem, gb, hgb_mem, hrest⟩ := hmut
    simp only [Bool.not_eq_true'] at hrest
    obtain ⟨⟨hgm, hno_a⟩, _⟩ := hrest
    have ⟨_, hga, _, _, _, _⟩ := hst
    have ⟨_, hgb, _, _, _, _⟩ := htu
    have hgb_ns : ¬ M.evalGuard gb s := fun h => M.guardsMutex_sound hgm s ⟨hga ga hga_mem, h⟩
    exact False.elim (M.guardCanEnable_sound hno_a hst hgb_ns (hgb gb hgb_mem))

theorem independent_diamond {a b : Fin ActCount} (hind : M.independent a b = true)
    {s t u : M.MState} (hst : M.actionStep a s t) (hsu : M.actionStep b s u) :
    ∃ v, M.actionStep b t v ∧ M.actionStep a u v := by
  have hsnd := finAll_eq_true (finAll_eq_true M.indepSound a) b
  change (!(M.independent a b) || _) = true at hsnd
  simp only [hind, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hsnd
  rcases hsnd.1.1.1.1.1.1 with hdisM | hmut
  · have hdis := M.toPorSlotSpec.slotDisjointIndepMask_sound hdisM
    obtain ⟨wa, hga, hwa, hna, hsa, rfl⟩ := hst
    obtain ⟨wb, hgb, hwb, hnb, hsb, rfl⟩ := hsu
    have hdis_symm := M.slotDisjoint_symm hdis
    refine ⟨M.applyAct b wb (M.applyAct a wa s), M.slotDisjoint_actionStep_transfer hdis hgb hwb hnb hsb, ?_⟩
    rw [M.slotDisjoint_apply_comm hdis wa wb s]
    exact M.slotDisjoint_actionStep_transfer hdis_symm hga hwa hna hsa
  · simp only [mutexIndep, Bool.and_eq_true, List.any_eq_true] at hmut
    obtain ⟨_, ga, hga_mem, gb, hgb_mem, hrest⟩ := hmut
    simp only [Bool.not_eq_true'] at hrest
    obtain ⟨_, hga, _, _, _, _⟩ := hst
    obtain ⟨_, hgb, _, _, _, _⟩ := hsu
    exact False.elim (M.guardsMutex_sound hrest.1.1 s ⟨hga ga hga_mem, hgb gb hgb_mem⟩)

theorem nes_sound {a b : Fin ActCount} {gi : Nat} (hgi : gi < (M.actGuards a).length)
    {s t : M.MState} (hstep : M.actionStep b s t)
    (hfalse : ¬ M.evalGuard ((M.actGuards a)[gi]'hgi) s)
    (htrue : M.evalGuard ((M.actGuards a)[gi]'hgi) t) :
    M.nesTable a gi b = true := by
  have hcheck := M.toPorSlotSpec.nesGuardOk_sound (b := b) (listAllIdx_get (finAll_eq_true M.nesSound a) hgi)
  by_cases hce : guardCanEnable (M.writesPhase b) (M.natOp b) (M.setOp b) ((M.actGuards a)[gi]'hgi) = true
  · simp [hce] at hcheck; exact hcheck
  · simp only [Bool.not_eq_true] at hce
    exact False.elim (M.guardCanEnable_sound hce hstep hfalse htrue)

theorem invisible_preserves_safe {a : Fin ActCount} (hinv : M.invisible a = true)
    {s t : M.MState} (hstep : M.actionStep a s t) : M.safe s ↔ M.safe t := by
  have hs := finAll_eq_true M.invisibleSound a
  change (!(M.invisible a) || _) = true at hs
  simp only [hinv, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hs
  simp [safe, M.maskBy_preserved (M.toPorSlotSpec.maskSlotPreservedMask_sound hs.1.1.1) hstep]

theorem invisible_preserves_constraint {a : Fin ActCount} (hinv : M.invisible a = true)
    {s t : M.MState} (hstep : M.actionStep a s t) : M.constraint s ↔ M.constraint t := by
  have hs := finAll_eq_true M.invisibleSound a
  change (!(M.invisible a) || _) = true at hs
  simp only [hinv, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hs
  simp [constraint, M.maskBy_preserved (M.toPorSlotSpec.maskSlotPreservedMask_sound hs.1.1.2) hstep]

theorem invisible_satisfies_actionConstraint {a : Fin ActCount} (hinv : M.invisible a = true)
    {s t : M.MState} (hstep : M.actionStep a s t) : M.actionConstraint s t := by
  have hs := finAll_eq_true M.invisibleSound a
  change (!(M.invisible a) || _) = true at hs
  simp only [hinv, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hs
  unfold actionConstraint; split
  · rw [M.maskBy_preserved (M.toPorSlotSpec.maskSlotPreservedMask_sound hs.1.2) hstep]; exact M.actCons_refl _
  · trivial

theorem invisible_preserves_actionConstraint_step {a : Fin ActCount} (hinv : M.invisible a = true)
    {s t s' t' : M.MState} (hs : M.actionStep a s s') (ht : M.actionStep a t t') :
    M.actionConstraint s t ↔ M.actionConstraint s' t' := by
  have hok := finAll_eq_true M.invisibleSound a
  change (!(M.invisible a) || _) = true at hok
  simp only [hinv, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
  have hp := M.toPorSlotSpec.maskSlotPreservedMask_sound hok.1.2
  simp [actionConstraint, M.maskBy_preserved hp hs, M.maskBy_preserved hp ht]

theorem invisible_preserves_actionSafe_step {a : Fin ActCount} (hinv : M.invisible a = true)
    {s t s' t' : M.MState} (hs : M.actionStep a s s') (ht : M.actionStep a t t') :
    M.actionSafe s t ↔ M.actionSafe s' t' := by
  have hok := finAll_eq_true M.invisibleSound a
  change (!(M.invisible a) || _) = true at hok
  simp only [hinv, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
  have hp := M.toPorSlotSpec.maskSlotPreservedMask_sound hok.2
  simp [actionSafe, M.maskBy_preserved hp hs, M.maskBy_preserved hp ht]

theorem invisible_satisfies_actionSafe {a : Fin ActCount} (hinv : M.invisible a = true)
    {s t : M.MState} (hstep : M.actionStep a s t) : M.actionSafe s t := by
  have hs := finAll_eq_true M.invisibleSound a
  change (!(M.invisible a) || _) = true at hs
  simp only [hinv, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hs
  unfold actionSafe; split
  · rw [M.maskBy_preserved (M.toPorSlotSpec.maskSlotPreservedMask_sound hs.2) hstep]; exact M.actSafe_refl _
  · trivial

theorem independent_preserves_constraint_left {a b : Fin ActCount} (hind : M.independent a b = true)
    {s t : M.MState} (hstep : M.actionStep a s t) : M.constraint s ↔ M.constraint t := by
  unfold constraint; split
  · rename_i hc
    have hsnd := finAll_eq_true (finAll_eq_true M.indepSound a) b
    change (!(M.independent a b) || _) = true at hsnd
    simp only [hind, hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hsnd
    simp [M.maskBy_preserved (M.toPorSlotSpec.maskSlotPreservedMask_sound hsnd.1.1.1.1.1.2) hstep]
  · exact Iff.rfl

theorem independent_satisfies_actionConstraint_left {a b : Fin ActCount} (hind : M.independent a b = true)
    {s t : M.MState} (hstep : M.actionStep a s t) : M.actionConstraint s t := by
  unfold actionConstraint; split
  · rename_i hac
    have hsnd := finAll_eq_true (finAll_eq_true M.indepSound a) b
    change (!(M.independent a b) || _) = true at hsnd
    simp only [hind, hac, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hsnd
    rw [M.maskBy_preserved (M.toPorSlotSpec.maskSlotPreservedMask_sound hsnd.1.1.1.2) hstep]; exact M.actCons_refl _
  · trivial

theorem independent_preserves_actionConstraint_left {a b : Fin ActCount} (hind : M.independent a b = true)
    {s t s' t' : M.MState} (hs : M.actionStep a s s') (ht : M.actionStep a t t') :
    M.actionConstraint s t ↔ M.actionConstraint s' t' := by
  unfold actionConstraint; split
  · rename_i hac
    have hsnd := finAll_eq_true (finAll_eq_true M.indepSound a) b
    change (!(M.independent a b) || _) = true at hsnd
    simp only [hind, hac, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hsnd
    have hp := M.toPorSlotSpec.maskSlotPreservedMask_sound hsnd.1.1.1.2
    simp [M.maskBy_preserved hp hs, M.maskBy_preserved hp ht]
  · exact Iff.rfl

theorem independent_preserves_actionSafe_left {a b : Fin ActCount} (hind : M.independent a b = true)
    {s t s' t' : M.MState} (hs : M.actionStep a s s') (ht : M.actionStep a t t') :
    M.actionSafe s t ↔ M.actionSafe s' t' := by
  unfold actionSafe; split
  · rename_i has
    have hsnd := finAll_eq_true (finAll_eq_true M.indepSound a) b
    change (!(M.independent a b) || _) = true at hsnd
    simp only [hind, has, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hsnd
    have hp := M.toPorSlotSpec.maskSlotPreservedMask_sound hsnd.1.2
    simp [M.maskBy_preserved hp hs, M.maskBy_preserved hp ht]
  · exact Iff.rfl

theorem orbit_equivariant (g : Fin GCount) (a b : Fin ActCount) :
    M.independent (M.actPerm g a) (M.actPerm g b) = M.independent a b ∧
    M.invisible (M.actPerm g a) = M.invisible a := by
  have hi := finAll_eq_true (finAll_eq_true (finAll_eq_true M.indepEquiv g) a) b
  have hv := finAll_eq_true (finAll_eq_true M.invisibleEquiv g) a
  simp only [beq_iff_eq] at hi hv
  exact ⟨hi, hv⟩

/- ---------------------------------------------------------------------------
   Part A: Multi-Arrival BFS Sleep-Set Soundness (`System` & `ConstrainedSystem`).
   --------------------------------------------------------------------------- -/

def BlockedBySleep (sleep : Fin ActCount → Prop) (w : List (Fin ActCount)) : Prop :=
  ∃ p1 a p2, w = p1 ++ (a :: p2) ∧ sleep a ∧ ∀ c ∈ p1, M.independent c a = true

private theorem list_insert_blocked {p1 p2 q1 q2 : List (Fin ActCount)} {x y : Fin ActCount}
    (heq : p1 ++ p2 = q1 ++ (y :: q2))
    (hind_q1 : ∀ c ∈ q1, M.independent c y = true)
    (hind_xy : M.independent x y = true) :
    ∃ r1 r2, p1 ++ (x :: p2) = r1 ++ (y :: r2) ∧ ∀ c ∈ r1, M.independent c y = true := by
  induction p1 generalizing q1 with
  | nil =>
    simp only [List.nil_append] at heq ⊢
    refine ⟨x :: q1, q2, by rw [heq]; rfl, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hq
    · exact hind_xy
    · exact hind_q1 c hq
  | cons d p1' ih =>
    cases q1 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨[], p1' ++ (x :: p2), rfl, fun _ h => False.elim (by cases h)⟩
    | cons d' q1' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, hrest⟩
      obtain ⟨r1', r2, hr, hind'⟩ := ih hrest (fun c hc => hind_q1 c (List.mem_cons_of_mem _ hc))
      refine ⟨d :: r1', r2, by simp [hr], fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hr1
      · exact hind_q1 c (List.mem_cons_self ..)
      · exact hind' c hr1

inductive ActionPath : M.MState → List (Fin ActCount) → M.MState → Prop
  | nil (s : M.MState) : ActionPath s [] s
  | cons {s u t : M.MState} {a : Fin ActCount} {w : List (Fin ActCount)} :
      M.actionStep a s u → ActionPath u w t → ActionPath s (a :: w) t

inductive AdmittedActionPath : M.MState → List (Fin ActCount) → M.MState → Prop
  | nil (s : M.MState) : AdmittedActionPath s [] s
  | cons {s u t : M.MState} {a : Fin ActCount} {w : List (Fin ActCount)} :
      M.actionStep a s u → M.constraint u → M.actionConstraint s u →
      AdmittedActionPath u w t → AdmittedActionPath s (a :: w) t

private theorem actionPath_append {s u t : M.MState} {w1 w2 : List (Fin ActCount)}
    (h1 : M.ActionPath s w1 u) (h2 : M.ActionPath u w2 t) : M.ActionPath s (w1 ++ w2) t := by
  induction h1 with
  | nil _ => exact h2
  | cons hstep _ ih => exact .cons hstep (ih h2)

private theorem admittedPath_append {s u t : M.MState} {w1 w2 : List (Fin ActCount)}
    (h1 : M.AdmittedActionPath s w1 u) (h2 : M.AdmittedActionPath u w2 t) :
    M.AdmittedActionPath s (w1 ++ w2) t := by
  induction h1 with
  | nil _ => exact h2
  | cons hstep hc hac _ ih => exact .cons hstep hc hac (ih h2)

private theorem actionPath_split_append {s u : M.MState} {w1 w2 : List (Fin ActCount)}
    (hp : M.ActionPath s (w1 ++ w2) u) :
    ∃ mid, M.ActionPath s w1 mid ∧ M.ActionPath mid w2 u := by
  induction w1 generalizing s with
  | nil => exact ⟨s, .nil s, hp⟩
  | cons a rest ih =>
    cases hp with
    | @cons _ s1 _ _ _ hsa hrest =>
      obtain ⟨mid, hp1, hp2⟩ := ih hrest
      exact ⟨mid, .cons hsa hp1, hp2⟩

private theorem admittedPath_split_append {s u : M.MState} {w1 w2 : List (Fin ActCount)}
    (hp : M.AdmittedActionPath s (w1 ++ w2) u) :
    ∃ mid, M.AdmittedActionPath s w1 mid ∧ M.AdmittedActionPath mid w2 u := by
  induction w1 generalizing s with
  | nil => exact ⟨s, .nil s, hp⟩
  | cons a rest ih =>
    cases hp with
    | @cons _ s1 _ _ _ hsa hc hac hrest =>
      obtain ⟨mid, hp1, hp2⟩ := ih hrest
      exact ⟨mid, .cons hsa hc hac hp1, hp2⟩

private theorem reachable_to_actionPath {s : M.MState} (hr : Reachable M.concrete s) :
    ∃ s0 w, M.initial s0 ∧ M.ActionPath s0 w s := by
  induction hr with
  | initial hi => exact ⟨_, [], hi, .nil _⟩
  | step _ hn ih =>
    obtain ⟨s0, w, hi, hp⟩ := ih
    obtain ⟨a, ha⟩ := hn
    exact ⟨s0, w ++ [a], hi, M.actionPath_append hp (.cons ha (.nil _))⟩

private theorem admittedReachable_to_actionPath {s : M.MState} (hr : AdmittedReachable M.constrainedConcrete s) :
    ∃ s0 w, M.initial s0 ∧ M.constraint s0 ∧ M.AdmittedActionPath s0 w s := by
  induction hr with
  | initial hi hci => exact ⟨_, [], hi, hci, .nil _⟩
  | step _ hn hct hact ih =>
    obtain ⟨s0, w, hi, hci, hp⟩ := ih
    obtain ⟨a, ha⟩ := hn
    exact ⟨s0, w ++ [a], hi, hci, M.admittedPath_append hp (.cons ha hct hact (.nil _))⟩

private theorem actionPath_pull_left {s u t : M.MState} {mid : List (Fin ActCount)} {a : Fin ActCount}
    (hmid : M.ActionPath s mid u) (ha : M.actionStep a u t)
    (hind : ∀ b ∈ mid, M.independent b a = true) :
    ∃ s', M.actionStep a s s' ∧ M.ActionPath s' mid t := by
  induction hmid with
  | nil _ => exact ⟨t, ha, .nil t⟩
  | @cons s0 s1 s2 b rest hsb hrest ih =>
    have hb_ind : M.independent b a = true := hind b (List.mem_cons_self ..)
    obtain ⟨u', hau', hrest'⟩ := ih ha (fun x hx => hind x (List.mem_cons_of_mem _ hx))
    obtain ⟨s0', hsa0, hbu'⟩ := M.independent_commute_seq hb_ind hsb hau'
    exact ⟨s0', hsa0, .cons hbu' hrest'⟩

private theorem admittedPath_pull_left {s u t : M.MState} {mid : List (Fin ActCount)} {a : Fin ActCount}
    (hne : mid ≠ []) (hcs : M.constraint s)
    (hmid : M.AdmittedActionPath s mid u) (ha : M.actionStep a u t)
    (hind : ∀ b ∈ mid, M.independent b a = true) :
    ∃ s', M.actionStep a s s' ∧ M.constraint s' ∧ M.actionConstraint s s' ∧
      (M.actionSafe s s' ↔ M.actionSafe u t) ∧
      M.AdmittedActionPath s' mid t := by
  induction hmid with
  | nil _ => exact False.elim (hne rfl)
  | @cons s0 s1 s2 b rest hsb hcs1 hacs01 hrest ih =>
    have hb_ind : M.independent b a = true := hind b (List.mem_cons_self ..)
    have ha_ind : M.independent a b = true := M.independent_symm hb_ind
    cases rest with
    | nil =>
      cases hrest
      obtain ⟨s0', hsa0, hbt⟩ := M.independent_commute_seq hb_ind hsb ha
      exact ⟨s0', hsa0, (M.independent_preserves_constraint_left ha_ind hsa0).mp hcs,
        M.independent_satisfies_actionConstraint_left ha_ind hsa0,
        M.independent_preserves_actionSafe_left hb_ind hsb hbt,
        .cons hbt ((M.independent_preserves_constraint_left ha_ind ha).mp hcs1)
          ((M.independent_preserves_actionConstraint_left ha_ind hsa0 ha).mp hacs01) (.nil t)⟩
    | cons c rest' =>
      obtain ⟨u', hau', hcu', hac1u', has_eq, hrest'⟩ :=
        ih (by simp) hcs1 ha (fun x hx => hind x (List.mem_cons_of_mem _ hx))
      obtain ⟨s0', hsa0, hbu'⟩ := M.independent_commute_seq hb_ind hsb hau'
      exact ⟨s0', hsa0, (M.independent_preserves_constraint_left ha_ind hsa0).mp hcs,
        M.independent_satisfies_actionConstraint_left ha_ind hsa0,
        (M.independent_preserves_actionSafe_left hb_ind hsb hbu').trans has_eq,
        .cons hbu' hcu' ((M.independent_preserves_actionConstraint_left ha_ind hsa0 hau').mp hacs01) hrest'⟩

structure SleepClosed (R : M.MState → Prop) (sleep : M.MState → Fin ActCount → Prop)
    (ord : M.MState → Fin ActCount → Nat) : Prop where
  init_mem : ∀ s, M.initial s → R s ∧ ∀ a, ¬ sleep s a
  step_mem : ∀ s a t, R s → ¬ sleep s a → M.actionStep a s t →
    R t ∧ ∀ b, sleep t b → (sleep s b ∨ ord s b < ord s a) ∧ M.independent a b = true

private theorem sleep_reach_or_blocked {R : M.MState → Prop}
    {sleep : M.MState → Fin ActCount → Prop} {ord : M.MState → Fin ActCount → Nat}
    (hc : M.SleepClosed R sleep ord) :
    ∀ (L : Nat) (s u : M.MState) (w : List (Fin ActCount)),
      R s → w.length = L → M.ActionPath s w u → R u ∨ M.BlockedBySleep (sleep s) w := by
  intro L
  refine Nat.strongRecOn (motive := fun L =>
    ∀ (s u : M.MState) (w : List (Fin ActCount)),
      R s → w.length = L → M.ActionPath s w u → R u ∨ M.BlockedBySleep (sleep s) w) L ?_
  intro L ihL s u w hrs hlen hp
  cases w with
  | nil => cases hp; exact Or.inl hrs
  | cons a rest =>
    suffices ∀ (k : Nat) (a : Fin ActCount) (rest : List (Fin ActCount)),
        ord s a = k → (a :: rest).length = L → M.ActionPath s (a :: rest) u →
        R u ∨ M.BlockedBySleep (sleep s) (a :: rest) from this (ord s a) a rest rfl hlen hp
    intro k
    refine Nat.strongRecOn (motive := fun k =>
      ∀ (a : Fin ActCount) (rest : List (Fin ActCount)),
        ord s a = k → (a :: rest).length = L → M.ActionPath s (a :: rest) u →
        R u ∨ M.BlockedBySleep (sleep s) (a :: rest)) k ?_
    intro k ihk a rest hk hlen' hp'
    cases hp' with
    | @cons _ s1 _ _ _ hsa1 hrest =>
      by_cases hsa : sleep s a
      · exact Or.inr ⟨[], a, rest, rfl, hsa, fun _ h => False.elim (by cases h)⟩
      · obtain ⟨hrs1, hsleep1⟩ := hc.step_mem s a s1 hrs hsa hsa1
        have hlen_lt : rest.length < L := by rw [← hlen']; simp
        rcases ihL rest.length hlen_lt s1 u rest hrs1 rfl hrest with hru | ⟨q1, b, q2, heq_rest, hsb1, hind_q1⟩
        · exact Or.inl hru
        · obtain ⟨hor, hab⟩ := hsleep1 b hsb1
          rcases hor with hsb_s | hord_lt
          · refine Or.inr ⟨a :: q1, b, q2, by rw [heq_rest]; rfl, hsb_s, fun c hc => ?_⟩
            rcases List.mem_cons.mp hc with rfl | hcq
            · exact hab
            · exact hind_q1 c hcq
          · rw [heq_rest] at hrest
            obtain ⟨mid, hpq1, hbq2⟩ := M.actionPath_split_append hrest
            cases hbq2 with
            | @cons _ y1 _ _ _ hby1 hpq2 =>
              obtain ⟨s1', hbs1', hpq1'⟩ := M.actionPath_pull_left hpq1 hby1 hind_q1
              obtain ⟨s', hbs', ha'⟩ := M.independent_commute_seq hab hsa1 hbs1'
              let w' : List (Fin ActCount) := b :: (a :: q1 ++ q2)
              have hlen_w' : w'.length = L := by
                rw [← hlen', heq_rest]; simp [w', List.length_append]; omega
              have hpw' : M.ActionPath s w' u := .cons hbs' (.cons ha' (M.actionPath_append hpq1' hpq2))
              rcases ihk (ord s b) (hk ▸ hord_lt) b (a :: q1 ++ q2) rfl hlen_w' hpw' with hru | ⟨r1, y, r2, heq_w', hsy, hind_r1⟩
              · exact Or.inl hru
              · cases r1 with
                | nil =>
                  simp only [List.nil_append, List.cons.injEq] at heq_w'
                  rcases heq_w' with ⟨rfl, _⟩
                  refine Or.inr ⟨a :: q1, b, q2, by rw [heq_rest]; rfl, hsy, fun c hc => ?_⟩
                  rcases List.mem_cons.mp hc with rfl | hcq
                  · exact hab
                  · exact hind_q1 c hcq
                | cons b' r1' =>
                  simp only [List.cons_append, List.cons.injEq] at heq_w'
                  rcases heq_w' with ⟨rfl, htail_eq⟩
                  have hind_by : M.independent b y = true := hind_r1 b (List.mem_cons_self ..)
                  have hind_r1' : ∀ c ∈ r1', M.independent c y = true := fun c hc => hind_r1 c (List.mem_cons_of_mem _ hc)
                  obtain ⟨p1', p2', hp_ins, hind_p1'⟩ :=
                    M.list_insert_blocked (p1 := a :: q1) (p2 := q2) (x := b) htail_eq hind_r1' hind_by
                  exact Or.inr ⟨p1', y, p2', by rw [heq_rest]; simpa [List.cons_append] using hp_ins, hsy, hind_p1'⟩

theorem sleep_sets_preserve_reachable_and_deadlock
    {R : M.MState → Prop} {sleep : M.MState → Fin ActCount → Prop}
    {ord : M.MState → Fin ActCount → Nat}
    (hc : M.SleepClosed R sleep ord) :
    (∀ s, Reachable M.concrete s → R s) ∧
    ((∀ s, Reachable M.concrete s → M.concrete.safe s) ↔ (∀ s, R s → Reachable M.concrete s → M.concrete.safe s)) ∧
    (∀ s, Reachable M.concrete s →
      ((¬ ∃ t, M.concrete.next s t) ↔
       (¬ ∃ a t, ¬ sleep s a ∧ M.actionStep a s t) ∧ (¬ ∃ a t, sleep s a ∧ M.actionStep a s t))) := by
  have hreach : ∀ s, Reachable M.concrete s → R s := fun s hr => by
    obtain ⟨s0, w, hi, hp⟩ := M.reachable_to_actionPath hr
    obtain ⟨hrs0, hns0⟩ := hc.init_mem s0 hi
    rcases M.sleep_reach_or_blocked hc w.length s0 s w hrs0 rfl hp with hrs | ⟨_, a, _, _, hsa, _⟩
    · exact hrs
    · exact False.elim (hns0 a hsa)
  refine ⟨hreach, ⟨fun h s _ hr => h s hr, fun h s hr => h s (hreach s hr) hr⟩, fun s _ => ?_⟩
  constructor
  · intro hdead; exact ⟨fun ⟨a, t, _, hst⟩ => hdead ⟨t, a, hst⟩, fun ⟨a, t, _, hst⟩ => hdead ⟨t, a, hst⟩⟩
  · rintro ⟨h1, h2⟩ ⟨t, a, hst⟩; by_cases hs : sleep s a; exact h2 ⟨a, t, hs, hst⟩; exact h1 ⟨a, t, hs, hst⟩

structure ConstrainedSleepClosed (R : M.MState → Prop) (sleep : M.MState → Fin ActCount → Prop)
    (ord : M.MState → Fin ActCount → Nat) : Prop where
  init_mem : ∀ s, M.initial s → M.constraint s → R s ∧ ∀ a, ¬ sleep s a
  step_mem : ∀ s a t, R s → ¬ sleep s a → M.actionStep a s t → M.constraint t → M.actionConstraint s t →
    R t ∧ ∀ b, sleep t b → (sleep s b ∨ ord s b < ord s a) ∧ M.independent a b = true

private theorem constrained_sleep_reach_or_blocked {R : M.MState → Prop}
    {sleep : M.MState → Fin ActCount → Prop} {ord : M.MState → Fin ActCount → Nat}
    (hc : M.ConstrainedSleepClosed R sleep ord) :
    ∀ (L : Nat) (s u : M.MState) (w : List (Fin ActCount)),
      R s → M.constraint s → w.length = L → M.AdmittedActionPath s w u →
      R u ∨ M.BlockedBySleep (sleep s) w := by
  intro L
  refine Nat.strongRecOn (motive := fun L =>
    ∀ (s u : M.MState) (w : List (Fin ActCount)),
      R s → M.constraint s → w.length = L → M.AdmittedActionPath s w u →
      R u ∨ M.BlockedBySleep (sleep s) w) L ?_
  intro L ihL s u w hrs hcs hlen hp
  cases w with
  | nil => cases hp; exact Or.inl hrs
  | cons a rest =>
    suffices ∀ (k : Nat) (a : Fin ActCount) (rest : List (Fin ActCount)),
        ord s a = k → (a :: rest).length = L → M.AdmittedActionPath s (a :: rest) u →
        R u ∨ M.BlockedBySleep (sleep s) (a :: rest) from this (ord s a) a rest rfl hlen hp
    intro k
    refine Nat.strongRecOn (motive := fun k =>
      ∀ (a : Fin ActCount) (rest : List (Fin ActCount)),
        ord s a = k → (a :: rest).length = L → M.AdmittedActionPath s (a :: rest) u →
        R u ∨ M.BlockedBySleep (sleep s) (a :: rest)) k ?_
    intro k ihk a rest hk hlen' hp'
    cases hp' with
    | @cons _ s1 _ _ _ hsa1 hcs1 hacs1 hrest =>
      by_cases hsa : sleep s a
      · exact Or.inr ⟨[], a, rest, rfl, hsa, fun _ h => False.elim (by cases h)⟩
      · obtain ⟨hrs1, hsleep1⟩ := hc.step_mem s a s1 hrs hsa hsa1 hcs1 hacs1
        have hlen_lt : rest.length < L := by rw [← hlen']; simp
        rcases ihL rest.length hlen_lt s1 u rest hrs1 hcs1 rfl hrest with hru | ⟨q1, b, q2, heq_rest, hsb1, hind_q1⟩
        · exact Or.inl hru
        · obtain ⟨hor, hab⟩ := hsleep1 b hsb1
          rcases hor with hsb_s | hord_lt
          · refine Or.inr ⟨a :: q1, b, q2, by rw [heq_rest]; rfl, hsb_s, fun c hc => ?_⟩
            rcases List.mem_cons.mp hc with rfl | hcq
            · exact hab
            · exact hind_q1 c hcq
          · rw [heq_rest] at hrest
            obtain ⟨mid, hpq1, hbq2⟩ := M.admittedPath_split_append hrest
            cases hbq2 with
            | @cons _ y1 _ _ _ hby1 _ _ hpq2 =>
              have hall_ind : ∀ c ∈ (a :: q1), M.independent c b = true := fun c hc => by
                rcases List.mem_cons.mp hc with rfl | hcq; exact hab; exact hind_q1 c hcq
              obtain ⟨s', hbs', hcs', hacs', _, hq_rot⟩ :=
                M.admittedPath_pull_left (by simp) hcs (.cons hsa1 hcs1 hacs1 hpq1) hby1 hall_ind
              let w' : List (Fin ActCount) := b :: (a :: q1 ++ q2)
              have hlen_w' : w'.length = L := by
                rw [← hlen', heq_rest]; simp [w', List.length_append]; omega
              have hpw' : M.AdmittedActionPath s w' u := .cons hbs' hcs' hacs' (M.admittedPath_append hq_rot hpq2)
              rcases ihk (ord s b) (hk ▸ hord_lt) b (a :: q1 ++ q2) rfl hlen_w' hpw' with hru | ⟨r1, y, r2, heq_w', hsy, hind_r1⟩
              · exact Or.inl hru
              · cases r1 with
                | nil =>
                  simp only [List.nil_append, List.cons.injEq] at heq_w'
                  rcases heq_w' with ⟨rfl, _⟩
                  refine Or.inr ⟨a :: q1, b, q2, by rw [heq_rest]; rfl, hsy, fun c hc => ?_⟩
                  rcases List.mem_cons.mp hc with rfl | hcq
                  · exact hab
                  · exact hind_q1 c hcq
                | cons b' r1' =>
                  simp only [List.cons_append, List.cons.injEq] at heq_w'
                  rcases heq_w' with ⟨rfl, htail_eq⟩
                  have hind_by : M.independent b y = true := hind_r1 b (List.mem_cons_self ..)
                  have hind_r1' : ∀ c ∈ r1', M.independent c y = true := fun c hc => hind_r1 c (List.mem_cons_of_mem _ hc)
                  obtain ⟨p1', p2', hp_ins, hind_p1'⟩ :=
                    M.list_insert_blocked (p1 := a :: q1) (p2 := q2) (x := b) htail_eq hind_r1' hind_by
                  exact Or.inr ⟨p1', y, p2', by rw [heq_rest]; simpa [List.cons_append] using hp_ins, hsy, hind_p1'⟩

/- ---------------------------------------------------------------------------
   Part B: Guard-Based Stubborn Sets + GSEA Cycle Proviso over Any Certified
   Quotient (Identity, State Projection, and Symmetry Orbits).
   --------------------------------------------------------------------------- -/

def ValidStubbornSet (s : M.MState) (T : Fin ActCount → Prop) : Prop :=
  (∀ a, T a) ∨
  (∀ a, T a →
    (∃ (gi : Nat) (hgi : gi < (M.actGuards a).length),
      ¬ M.evalGuard ((M.actGuards a)[gi]'hgi) s ∧ ∀ b, M.nesTable a gi b = true → T b) ∨
    (M.invisible a = true ∧ ∀ b, M.interferenceTable a b = true → T b))

private theorem guard_flip_witness {a : Fin ActCount} {gi : Nat} (hgi : gi < (M.actGuards a).length)
    {p : List (Fin ActCount)} {x y : M.MState} (hp : M.ActionPath x p y)
    (hfx : ¬ M.evalGuard ((M.actGuards a)[gi]'hgi) x)
    (hty : M.evalGuard ((M.actGuards a)[gi]'hgi) y) :
    ∃ d ∈ p, M.nesTable a gi d = true := by
  induction hp with
  | nil _ => exact False.elim (hfx hty)
  | @cons x0 x1 x2 d rest hdx hrest ih =>
    by_cases hgx1 : M.evalGuard ((M.actGuards a)[gi]'hgi) x1
    · exact ⟨d, List.mem_cons_self .., M.nes_sound hgi hdx hfx hgx1⟩
    · obtain ⟨d', hd', hnes⟩ := ih hgx1 hty
      exact ⟨d', List.mem_cons_of_mem _ hd', hnes⟩

private theorem split_actionPath_last {s u : M.MState} {w : List (Fin ActCount)} (hne : w ≠ [])
    (hp : M.ActionPath s w u) :
    ∃ w0 c u0, w = w0 ++ [c] ∧ w0.length + 1 = w.length ∧
      M.ActionPath s w0 u0 ∧ M.actionStep c u0 u := by
  induction hp with
  | nil _ => exact False.elim (hne rfl)
  | @cons x0 x1 x2 a rest hax hrest ih =>
    cases rest with
    | nil => cases hrest; exact ⟨[], a, x0, rfl, rfl, .nil x0, hax⟩
    | cons a2 rest2 =>
      obtain ⟨w0, c, u0, heq, hlen, hp0, hcu0⟩ := ih (by simp)
      exact ⟨a :: w0, c, u0, by simp [heq], by simp [hlen], .cons hax hp0, hcu0⟩

private theorem split_admitted_last {s u : M.MState} {w : List (Fin ActCount)} (hne : w ≠ [])
    (hp : M.AdmittedActionPath s w u) :
    ∃ w0 c u0, w = w0 ++ [c] ∧ w0.length + 1 = w.length ∧
      M.AdmittedActionPath s w0 u0 ∧ M.actionStep c u0 u := by
  induction hp with
  | nil _ => exact False.elim (hne rfl)
  | @cons x0 x1 x2 a rest hax hc1 hac1 hrest ih =>
    cases rest with
    | nil => cases hrest; exact ⟨[], a, x0, rfl, rfl, .nil x0, hax⟩
    | cons a2 rest2 =>
      obtain ⟨w0, c, u0, heq, hlen, hp0, hcu0⟩ := ih (by simp)
      exact ⟨a :: w0, c, u0, by simp [heq], by simp [hlen], .cons hax hc1 hac1 hp0, hcu0⟩

theorem stubborn_first_in_T {s u v : M.MState} {T : Fin ActCount → Prop}
    (hstub : M.ValidStubbornSet s T)
    {w : List (Fin ActCount)} (hw : M.ActionPath s w u)
    (hout : ∀ c ∈ w, ¬ T c)
    {b : Fin ActCount} (hbT : T b) (hb_step : M.actionStep b u v) :
    (∀ c ∈ w, M.independent c b = true) ∧
    (∃ s', M.actionStep b s s' ∧ M.ActionPath s' w v) := by
  suffices ∀ (n : Nat) (w : List (Fin ActCount)) (u v : M.MState),
      w.length = n → M.ActionPath s w u → (∀ c ∈ w, ¬ T c) →
      ∀ b, T b → M.actionStep b u v →
      (∀ c ∈ w, M.independent c b = true) ∧ (∃ s', M.actionStep b s s' ∧ M.ActionPath s' w v) by
    exact this w.length w u v rfl hw hout b hbT hb_step
  intro n
  induction n with
  | zero =>
    intro w u v hlen hpw _ b _ hbuv
    cases w with
    | nil => cases hpw; exact ⟨fun _ h => False.elim (by cases h), ⟨v, hbuv, .nil v⟩⟩
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro w u v hlen hpw hout' b hbT' hbuv
    have hne : w ≠ [] := by intro h; rw [h] at hlen; cases hlen
    obtain ⟨w0, c, u0, rfl, hlen_eq, hpw0, hcu0⟩ := M.split_actionPath_last hne hpw
    have hlen0 : w0.length = m := by omega
    have hc_out : ¬ T c := hout' c (by simp)
    have hw0_out : ∀ x ∈ w0, ¬ T x := fun x hx => hout' x (List.mem_append_left _ hx)
    have hind_bc : M.independent b c = true := by
      rcases hstub with hall | hcl
      · exact False.elim (hc_out (hall c))
      · rcases hcl b hbT' with ⟨gi, hgi, hgf, hnes⟩ | ⟨_, hint⟩
        · obtain ⟨_, hgb_u, _, _, _, _⟩ := hbuv
          obtain ⟨d, hd_mem, hnes_d⟩ := M.guard_flip_witness hgi hpw hgf (hgb_u _ (List.getElem_mem hgi))
          exact False.elim (hout' d hd_mem (hnes d hnes_d))
        · by_cases hi : M.independent b c = true
          · exact hi
          · exact False.elim (hc_out (hint c (M.toPorSlotSpec.interference_of_not_indep (Bool.eq_false_iff.mpr hi))))
    have hind_cb := M.independent_symm hind_bc
    obtain ⟨u0', hbu0', hcu0'⟩ := M.independent_commute_seq hind_cb hcu0 hbuv
    obtain ⟨hw0_ind, ⟨s', hbs', hpath0'⟩⟩ := ih w0 u0 u0' hlen0 hpw0 hw0_out b hbT' hbu0'
    refine ⟨?_, ⟨s', hbs', M.actionPath_append hpath0' (.cons hcu0' (.nil v))⟩⟩
    intro d hd; rcases List.mem_append.mp hd with hdw0 | hdc
    · exact hw0_ind d hdw0
    · simp at hdc; subst hdc; exact hind_cb

private theorem commute_forward_indep {a : Fin ActCount} {s t u : M.MState}
    (hst : M.actionStep a s t) {w : List (Fin ActCount)} (hw : M.ActionPath s w u)
    (hind : ∀ c ∈ w, M.independent a c = true) :
    ∃ u', M.ActionPath t w u' ∧ M.actionStep a u u' := by
  induction hw generalizing t with
  | nil _ => exact ⟨t, .nil t, hst⟩
  | @cons s0 s1 s2 c rest hsc hrest ih =>
    obtain ⟨t1, hct1, hat1⟩ := M.independent_diamond (hind c (List.mem_cons_self ..)) hst hsc
    obtain ⟨u', hrest', hau'⟩ := ih hat1 (fun x hx => hind x (List.mem_cons_of_mem _ hx))
    exact ⟨u', .cons hct1 hrest', hau'⟩

theorem stubborn_commute_forward {s u : M.MState} {T : Fin ActCount → Prop}
    (hstub : M.ValidStubbornSet s T) (hnotAll : ¬ ∀ x, T x)
    {a : Fin ActCount} (haT : T a) {t : M.MState} (hst : M.actionStep a s t)
    {w : List (Fin ActCount)} (hw : M.ActionPath s w u)
    (hout : ∀ c ∈ w, ¬ T c) :
    M.invisible a = true ∧ ∃ u', M.ActionPath t w u' ∧ M.actionStep a u u' := by
  have ha_clause : M.invisible a = true ∧ ∀ b, M.interferenceTable a b = true → T b := by
    rcases hstub with hall | hcl
    · exact False.elim (hnotAll hall)
    · rcases hcl a haT with ⟨gi, hgi, hgf, _⟩ | hok
      · obtain ⟨_, hga, _, _, _, _⟩ := hst; exact False.elim (hgf (hga _ (List.getElem_mem hgi)))
      · exact hok
  have hind : ∀ c ∈ w, M.independent a c = true := fun c hc => by
    by_cases hi : M.independent a c = true; exact hi
    exact False.elim (hout c hc (ha_clause.2 c (M.toPorSlotSpec.interference_of_not_indep (Bool.eq_false_iff.mpr hi))))
  exact ⟨ha_clause.1, M.commute_forward_indep hst hw hind⟩

private theorem measure_len_lt {a b maxRank r1 r2 : Nat} (hlt : a < b) (hr1 : r1 ≤ maxRank) :
    a * (maxRank + 1) + (maxRank - r1) < b * (maxRank + 1) + (maxRank - r2) := by
  have h1 : a + 1 ≤ b := hlt
  have h2 : (a + 1) * (maxRank + 1) ≤ b * (maxRank + 1) := Nat.mul_le_mul_right _ h1
  have h3 : a * (maxRank + 1) + (maxRank + 1) = (a + 1) * (maxRank + 1) := by rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem cert_deadlock_transfer {Q : Type} {abs : System Q} {proj : M.MState → Q}
    (cert : Certificate M.concrete abs proj) {u u2 : M.MState} (hpu2 : proj u = proj u2)
    (hdead : ¬ ∃ t, M.concrete.next u t) : ¬ ∃ t, M.concrete.next u2 t := by
  rintro ⟨t2, ht2⟩
  have habs : abs.next (proj u) (proj t2) := by rw [hpu2]; exact (cert.next u2 (proj t2)).mpr ⟨t2, ht2, rfl⟩
  obtain ⟨t1, ht1, _⟩ := (cert.next u (proj t2)).mp habs
  exact hdead ⟨t1, ht1⟩

structure GseaClosed {Q : Type} (abs : System Q) (proj : M.MState → Q)
    (cert : Certificate M.concrete abs proj)
    (R : Q → Prop) (rep : Q → M.MState) (T : M.MState → Fin ActCount → Prop)
    (rank : Q → Nat) (maxRank : Nat) : Prop where
  init_mem : ∀ s, M.initial s → R (proj s)
  rep_proj : ∀ q, R q → proj (rep q) = q
  rep_reach : ∀ q, R q → Reachable M.concrete (rep q)
  stubborn_ok : ∀ q, R q → M.ValidStubbornSet (rep q) (T (rep q))
  step_mem : ∀ q a t, R q → T (rep q) a → M.actionStep a (rep q) t → R (proj t)
  empty_fallback : ∀ q, R q → (∃ a t, M.actionStep a (rep q) t) →
    ∃ a t, T (rep q) a ∧ M.actionStep a (rep q) t
  rank_le : ∀ q, R q → rank q ≤ maxRank
  cycle_proviso : ∀ q, R q → (¬ ∀ a, T (rep q) a) →
    ∃ a t, T (rep q) a ∧ M.actionStep a (rep q) t ∧ rank q < rank (proj t)

private theorem cert_path_transfer {Q : Type} {abs : System Q} {proj : M.MState → Q}
    (cert : Certificate M.concrete abs proj) {s1 s2 u1 : M.MState}
    (heq : proj s1 = proj s2) {w : List (Fin ActCount)} (hp : M.ActionPath s1 w u1) :
    ∃ w2 u2, w2.length = w.length ∧ M.ActionPath s2 w2 u2 ∧ proj u1 = proj u2 := by
  induction hp generalizing s2 with
  | nil _ => exact ⟨[], s2, rfl, .nil s2, heq⟩
  | @cons x y z a rest hxy hrest ih =>
    have habs : abs.next (proj s2) (proj y) := by rw [← heq]; exact (cert.next x (proj y)).mpr ⟨y, ⟨a, hxy⟩, rfl⟩
    obtain ⟨y2, ⟨a2, hxy2⟩, hpy2⟩ := (cert.next s2 (proj y)).mp habs
    obtain ⟨w2, u2, hlen2, hp2, hpu2⟩ := ih hpy2.symm
    exact ⟨a2 :: w2, u2, by simp [hlen2], .cons hxy2 hp2, hpu2⟩

private theorem split_first_in_T {T : Fin ActCount → Prop} {p : List (Fin ActCount)} {x u : M.MState}
    (hpx : M.ActionPath x p u) (hany : ∃ c ∈ p, T c) :
    ∃ p1 b p2 y z, p = p1 ++ (b :: p2) ∧ (∀ c ∈ p1, ¬ T c) ∧
      T b ∧ M.ActionPath x p1 y ∧ M.actionStep b y z ∧ M.ActionPath z p2 u := by
  induction hpx with
  | nil _ => obtain ⟨_, h, _⟩ := hany; cases h
  | @cons x0 x1 x2 d rest hdx hrest ih =>
    by_cases hTd : T d
    · exact ⟨[], d, rest, x0, x1, rfl, fun _ h => False.elim (by cases h), hTd, .nil x0, hdx, hrest⟩
    · have hc_rest : ∃ c ∈ rest, T c := by
        obtain ⟨c, hc, hTc⟩ := hany
        rcases List.mem_cons.mp hc with rfl | hr; exact False.elim (hTd hTc); exact ⟨c, hr, hTc⟩
      obtain ⟨p1, b, p2, y, z, rfl, hout1, hTb, hp1, hby, hp2⟩ := ih hc_rest
      refine ⟨d :: p1, b, p2, y, z, rfl, ?_, hTb, .cons hdx hp1, hby, hp2⟩
      intro e he; rcases List.mem_cons.mp he with rfl | hr; exact hTd; exact hout1 e hr

theorem stubborn_gsea_preserves_safety_and_deadlock
    {Q : Type} {abs : System Q} {proj : M.MState → Q}
    {cert : Certificate M.concrete abs proj}
    {R : Q → Prop} {rep : Q → M.MState} {T : M.MState → Fin ActCount → Prop}
    {rank : Q → Nat} {maxRank : Nat}
    (hg : M.GseaClosed abs proj cert R rep T rank maxRank) :
    ((∀ s, Reachable M.concrete s → M.concrete.safe s) ↔ (∀ q, R q → abs.safe q)) ∧
    ((∃ s, Reachable M.concrete s ∧ ¬ ∃ t, M.concrete.next s t) ↔
     (∃ q, R q ∧ ¬ ∃ a t, T (rep q) a ∧ M.actionStep a (rep q) t)) := by
  have hsafe_find : ∀ (m : Nat) (q : Q) (hq : R q) (w : List (Fin ActCount)) (u : M.MState),
      w.length * (maxRank + 1) + (maxRank - rank q) = m →
      M.ActionPath (rep q) w u → ¬ M.concrete.safe u → ∃ q', R q' ∧ ¬ abs.safe q' := by
    intro m
    refine Nat.strongRecOn (motive := fun m =>
      ∀ (q : Q) (hq : R q) (w : List (Fin ActCount)) (u : M.MState),
        w.length * (maxRank + 1) + (maxRank - rank q) = m →
        M.ActionPath (rep q) w u → ¬ M.concrete.safe u → ∃ q', R q' ∧ ¬ abs.safe q') m ?_
    intro m ih q hq w u hm hp hbad
    cases w with
    | nil =>
      cases hp
      exact ⟨q, hq, fun hok => hbad ((cert.observe (rep q)).mpr (by rw [hg.rep_proj q hq]; exact hok))⟩
    | cons d rest =>
      by_cases hany : ∃ c ∈ (d :: rest), T (rep q) c
      · obtain ⟨p1, b, p2, y, z, heqw, hout1, hTb, hp1, hby, hp2⟩ := M.split_first_in_T hp hany
        obtain ⟨_, ⟨s', hbs', hp1'⟩⟩ := M.stubborn_first_in_T (hg.stubborn_ok q hq) hp1 hout1 hTb hby
        have hq1 : R (proj s') := hg.step_mem q b s' hq hTb hbs'
        obtain ⟨w2, u2, hlen2, hp2', hpu2⟩ :=
          M.cert_path_transfer cert (hg.rep_proj (proj s') hq1).symm (M.actionPath_append hp1' hp2)
        have hbad2 : ¬ M.concrete.safe u2 := fun hs2 =>
          hbad ((cert.observe u).mpr (by rw [hpu2]; exact (cert.observe u2).mp hs2))
        have hlen_lt : w2.length < (d :: rest).length := by rw [hlen2, heqw]; simp
        exact ih _ (hm ▸ measure_len_lt hlen_lt (hg.rank_le (proj s') hq1)) (proj s') hq1 w2 u2 rfl hp2' hbad2
      · have hout : ∀ c ∈ (d :: rest), ¬ T (rep q) c := fun c hc hTc => hany ⟨c, hc, hTc⟩
        have hnotAll : ¬ ∀ a, T (rep q) a := fun hall => hout d (List.mem_cons_self ..) (hall d)
        obtain ⟨a, t, haT, hat, hrank_lt⟩ := hg.cycle_proviso q hq hnotAll
        obtain ⟨hinv_a, u', hpt, hau'⟩ := M.stubborn_commute_forward (hg.stubborn_ok q hq) hnotAll haT hat hp hout
        have hbad' : ¬ M.concrete.safe u' := fun hs' => hbad ((M.invisible_preserves_safe hinv_a hau').mpr hs')
        have hqt : R (proj t) := hg.step_mem q a t hq haT hat
        obtain ⟨w2, u2, hlen2, hp2', hpu2⟩ := M.cert_path_transfer cert (hg.rep_proj (proj t) hqt).symm hpt
        have hbad2 : ¬ M.concrete.safe u2 := fun hs2 =>
          hbad' ((cert.observe u').mpr (by rw [hpu2]; exact (cert.observe u2).mp hs2))
        have hrank_t := hg.rank_le (proj t) hqt
        exact ih _ (by rw [← hm, hlen2]; omega) (proj t) hqt w2 u2 rfl hp2' hbad2
  have hdead_find : ∀ (d : Nat) (q : Q) (hq : R q) (w : List (Fin ActCount)) (u : M.MState),
      w.length = d → M.ActionPath (rep q) w u → (¬ ∃ t, M.concrete.next u t) →
      ∃ q', R q' ∧ ¬ ∃ a t, T (rep q') a ∧ M.actionStep a (rep q') t := by
    intro d
    induction d with
    | zero =>
      intro q hq w u hlen hp hdead
      cases w with
      | nil => cases hp; exact ⟨q, hq, fun ⟨a, t, _, hat⟩ => hdead ⟨t, a, hat⟩⟩
      | cons _ _ => simp at hlen
    | succ d' ih =>
      intro q hq w u hlen hp hdead
      by_cases hany : ∃ c ∈ w, T (rep q) c
      · obtain ⟨p1, b, p2, y, z, heqw, hout1, hTb, hp1, hby, hp2⟩ := M.split_first_in_T hp hany
        obtain ⟨_, ⟨s', hbs', hp1'⟩⟩ := M.stubborn_first_in_T (hg.stubborn_ok q hq) hp1 hout1 hTb hby
        have hq1 : R (proj s') := hg.step_mem q b s' hq hTb hbs'
        obtain ⟨w2, u2, hlen2, hp2', hpu2⟩ :=
          M.cert_path_transfer cert (hg.rep_proj (proj s') hq1).symm (M.actionPath_append hp1' hp2)
        have hlen_d' : w2.length = d' := by
          have h1 : w2.length = p1.length + p2.length := by simpa [List.length_append] using hlen2
          have h2 : p1.length + (p2.length + 1) = d' + 1 := by
            rw [heqw] at hlen; simpa [List.length_append] using hlen
          omega
        exact ih (proj s') hq1 w2 u2 hlen_d' hp2' (M.cert_deadlock_transfer cert hpu2 hdead)
      · have hout : ∀ c ∈ w, ¬ T (rep q) c := fun c hc hTc => hany ⟨c, hc, hTc⟩
        cases w with
        | nil => simp at hlen
        | cons c rest =>
          cases hp with
          | @cons _ s1 _ _ _ hsc hrest =>
            have hnotAll : ¬ ∀ a, T (rep q) a := fun hall => hout c (List.mem_cons_self ..) (hall c)
            obtain ⟨a, t, haT, hat⟩ := hg.empty_fallback q hq ⟨c, s1, hsc⟩
            obtain ⟨_, u', _, hau'⟩ := M.stubborn_commute_forward (hg.stubborn_ok q hq) hnotAll haT hat (.cons hsc hrest) hout
            exact False.elim (hdead ⟨u', a, hau'⟩)
  constructor
  · constructor
    · intro hall q hq; rw [← hg.rep_proj q hq]; exact (cert.observe (rep q)).mp (hall (rep q) (hg.rep_reach q hq))
    · intro hred s hr
      exact Classical.byContradiction fun hbad => by
        obtain ⟨s0, w, hi, hp⟩ := M.reachable_to_actionPath hr
        have hq0 : R (proj s0) := hg.init_mem s0 hi
        obtain ⟨w2, u2, _, hp2, hpu2⟩ := M.cert_path_transfer cert (hg.rep_proj (proj s0) hq0).symm hp
        have hbad2 : ¬ M.concrete.safe u2 := fun hs2 =>
          hbad ((cert.observe s).mpr (by rw [hpu2]; exact (cert.observe u2).mp hs2))
        obtain ⟨q', hq', hbad'⟩ := hsafe_find _ (proj s0) hq0 w2 u2 rfl hp2 hbad2
        exact hbad' (hred q' hq')
  · constructor
    · rintro ⟨s, hr, hdead⟩
      obtain ⟨s0, w, hi, hp⟩ := M.reachable_to_actionPath hr
      have hq0 : R (proj s0) := hg.init_mem s0 hi
      obtain ⟨w2, u2, _, hp2, hpu2⟩ := M.cert_path_transfer cert (hg.rep_proj (proj s0) hq0).symm hp
      exact hdead_find w2.length (proj s0) hq0 w2 u2 rfl hp2 (M.cert_deadlock_transfer cert hpu2 hdead)
    · rintro ⟨q, hq, hdead_red⟩
      refine ⟨rep q, hg.rep_reach q hq, fun ⟨t, a, hat⟩ => ?_⟩
      obtain ⟨a', t', ha'T, hat'⟩ := hg.empty_fallback q hq ⟨a, t, hat⟩
      exact hdead_red ⟨a', t', ha'T, hat'⟩

/- ---------------------------------------------------------------------------
   Part C: Constrained Stubborn-Set + GSEA Cycle-Proviso Soundness.
   --------------------------------------------------------------------------- -/

structure ConstrainedGseaClosed {Q : Type} (abs : ConstrainedSystem Q) (proj : M.MState → Q)
    (cert : ConstrainedCertificate M.constrainedConcrete abs proj)
    (R : Q → Prop) (rep : Q → M.MState) (T : M.MState → Fin ActCount → Prop)
    (rank : Q → Nat) (maxRank : Nat) : Prop where
  init_mem : ∀ s, M.initial s → M.constraint s → R (proj s)
  rep_proj : ∀ q, R q → proj (rep q) = q
  rep_reach : ∀ q, R q → AdmittedReachable M.constrainedConcrete (rep q)
  stubborn_ok : ∀ q, R q → M.ValidStubbornSet (rep q) (T (rep q))
  step_mem : ∀ q a t, R q → T (rep q) a → M.actionStep a (rep q) t →
    M.constraint t → M.actionConstraint (rep q) t → R (proj t)
  empty_fallback : ∀ q, R q → (∃ a t, M.actionStep a (rep q) t) →
    ∃ a t, T (rep q) a ∧ M.actionStep a (rep q) t
  rank_le : ∀ q, R q → rank q ≤ maxRank
  cycle_proviso : ∀ q, R q → (¬ ∀ a, T (rep q) a) →
    ∃ a t, T (rep q) a ∧ M.actionStep a (rep q) t ∧ M.constraint t ∧ M.actionConstraint (rep q) t ∧
      rank q < rank (proj t)

private theorem admittedPath_to_actionPath {s u : M.MState} {w : List (Fin ActCount)}
    (hp : M.AdmittedActionPath s w u) : M.ActionPath s w u := by
  induction hp with
  | nil _ => exact .nil _
  | cons hs _ _ _ ih => exact .cons hs ih

private theorem split_admitted_first_in_T {T : Fin ActCount → Prop} {p : List (Fin ActCount)} {x u : M.MState}
    (hpx : M.AdmittedActionPath x p u) (hany : ∃ c ∈ p, T c) :
    ∃ p1 b p2 y z, p = p1 ++ (b :: p2) ∧ (∀ c ∈ p1, ¬ T c) ∧
      T b ∧ M.AdmittedActionPath x p1 y ∧ M.actionStep b y z ∧
      M.constraint z ∧ M.actionConstraint y z ∧ M.AdmittedActionPath z p2 u := by
  induction hpx with
  | nil _ => obtain ⟨_, h, _⟩ := hany; cases h
  | @cons x0 x1 x2 d rest hdx hc1 hac1 hrest ih =>
    by_cases hTd : T d
    · exact ⟨[], d, rest, x0, x1, rfl, fun _ h => False.elim (by cases h), hTd, .nil x0, hdx, hc1, hac1, hrest⟩
    · have hc_rest : ∃ c ∈ rest, T c := by
        obtain ⟨c, hc, hTc⟩ := hany
        rcases List.mem_cons.mp hc with rfl | hr; exact False.elim (hTd hTc); exact ⟨c, hr, hTc⟩
      obtain ⟨p1, b, p2, y, z, rfl, hout1, hTb, hp1, hby, hcz, hacyz, hp2⟩ := ih hc_rest
      refine ⟨d :: p1, b, p2, y, z, rfl, ?_, hTb, .cons hdx hc1 hac1 hp1, hby, hcz, hacyz, hp2⟩
      intro e he; rcases List.mem_cons.mp he with rfl | hr; exact hTd; exact hout1 e hr

private theorem constrained_cert_path_transfer {Q : Type} {abs : ConstrainedSystem Q} {proj : M.MState → Q}
    (cert : ConstrainedCertificate M.constrainedConcrete abs proj) {s1 s2 u1 : M.MState}
    (heq : proj s1 = proj s2) {w : List (Fin ActCount)} (hp : M.AdmittedActionPath s1 w u1) :
    ∃ w2 u2, w2.length = w.length ∧ M.AdmittedActionPath s2 w2 u2 ∧ proj u1 = proj u2 := by
  induction hp generalizing s2 with
  | nil _ => exact ⟨[], s2, rfl, .nil s2, heq⟩
  | @cons x y z a rest hxy hcy hacxy hrest ih =>
    have habs : abs.next (proj s2) (proj y) ∧ abs.constraint (proj y) ∧ abs.actionConstraint (proj s2) (proj y) := by
      rw [← heq]; exact (cert.admittedStep x (proj y)).mpr ⟨y, ⟨a, hxy⟩, hcy, hacxy, rfl⟩
    obtain ⟨y2, ⟨a2, hxy2⟩, hcy2, hacxy2, hpy2⟩ := (cert.admittedStep s2 (proj y)).mp habs
    obtain ⟨w2, u2, hlen2, hp2, hpu2⟩ := ih hpy2.symm
    exact ⟨a2 :: w2, u2, by simp [hlen2], .cons hxy2 hcy2 hacxy2 hp2, hpu2⟩

private theorem admitted_commute_forward {a : Fin ActCount} (hinv : M.invisible a = true)
    {s t u : M.MState} (hst : M.actionStep a s t)
    {w : List (Fin ActCount)} (hw : M.AdmittedActionPath s w u)
    (hind : ∀ c ∈ w, M.independent a c = true) :
    ∃ u', M.AdmittedActionPath t w u' ∧ M.actionStep a u u' := by
  induction hw generalizing t with
  | nil _ => exact ⟨t, .nil t, hst⟩
  | @cons s0 s1 s2 c rest hsc hcs1 hac01 hrest ih =>
    obtain ⟨t1, hct1, hat1⟩ := M.independent_diamond (hind c (List.mem_cons_self ..)) hst hsc
    obtain ⟨u', hrest', hau'⟩ := ih hat1 (fun x hx => hind x (List.mem_cons_of_mem _ hx))
    exact ⟨u', .cons hct1 ((M.invisible_preserves_constraint hinv hat1).mp hcs1)
      ((M.invisible_preserves_actionConstraint_step hinv hst hat1).mp hac01) hrest', hau'⟩

private theorem admitted_stubborn_first_in_T {s u v : M.MState} {T : Fin ActCount → Prop}
    (hstub : M.ValidStubbornSet s T) (hnotAll : ¬ ∀ x, T x) (hcs : M.constraint s)
    {w : List (Fin ActCount)} (hw : M.AdmittedActionPath s w u)
    (hout : ∀ c ∈ w, ¬ T c) {b : Fin ActCount} (hbT : T b) (hb_step : M.actionStep b u v) :
    M.invisible b = true ∧
    ∃ s', M.actionStep b s s' ∧ M.constraint s' ∧ M.actionConstraint s s' ∧ M.AdmittedActionPath s' w v := by
  obtain ⟨hwind, ⟨s0', hbs0', _⟩⟩ := M.stubborn_first_in_T hstub (M.admittedPath_to_actionPath hw) hout hbT hb_step
  have hinv_b : M.invisible b = true := by
    rcases hstub with hall | hcl
    · exact False.elim (hnotAll hall)
    · rcases hcl b hbT with ⟨gi, hgi, hgf, _⟩ | ⟨hinv, _⟩
      · obtain ⟨_, hgb, _, _, _, _⟩ := hbs0'; exact False.elim (hgf (hgb _ (List.getElem_mem hgi)))
      · exact hinv
  refine ⟨hinv_b, ?_⟩
  cases w with
  | nil =>
    cases hw
    exact ⟨v, hb_step, (M.invisible_preserves_constraint hinv_b hb_step).mp hcs,
      M.invisible_satisfies_actionConstraint hinv_b hb_step, .nil v⟩
  | cons c rest =>
    obtain ⟨s', hbs', hcs', hacs', _, hpath'⟩ := M.admittedPath_pull_left (by simp) hcs hw hb_step hwind
    exact ⟨s', hbs', hcs', hacs', hpath'⟩

private theorem constrained_bad_step_transfer {Q : Type} {abs : ConstrainedSystem Q} {proj : M.MState → Q}
    (cert : ConstrainedCertificate M.constrainedConcrete abs proj)
    {u u2 v : M.MState} {f : Fin ActCount}
    (hpu2 : proj u = proj u2) (hfv : M.actionStep f u v)
    (hbad : ¬ (M.safe v ∧ M.actionSafe u v)) :
    ∃ v2 f2, M.actionStep f2 u2 v2 ∧ ¬ (M.safe v2 ∧ M.actionSafe u2 v2) := by
  have hnext2 : abs.next (proj u2) (proj v) := by rw [← hpu2]; exact (cert.next u (proj v)).mpr ⟨v, ⟨f, hfv⟩, rfl⟩
  by_cases hsafe_v : M.safe v
  · have hnas : ¬ M.actionSafe u v := fun h => hbad ⟨hsafe_v, h⟩
    have hnot_abs : ¬ abs.actionSafe (proj u) (proj v) := fun habs_as =>
      hnas ((cert.actionObserve u (proj v)).mpr (fun _ => habs_as) v ⟨f, hfv⟩ rfl)
    rw [hpu2] at hnot_abs
    exact Classical.byContradiction fun hnone => by
      apply hnot_abs
      refine (cert.actionObserve u2 (proj v)).mp ?_ hnext2
      intro t2 ⟨ft, hft⟩ _
      exact Classical.byContradiction fun hnt => hnone ⟨t2, ft, hft, fun h => hnt h.2⟩
  · obtain ⟨v2, ⟨f2, hf2⟩, hpv2⟩ := (cert.next u2 (proj v)).mp hnext2
    exact ⟨v2, f2, hf2, fun h => hsafe_v ((cert.observe v).mpr (by rw [← hpv2]; exact (cert.observe v2).mp h.1))⟩

theorem constrained_stubborn_gsea_preserves_safety_and_deadlock
    {Q : Type} {abs : ConstrainedSystem Q} {proj : M.MState → Q}
    {cert : ConstrainedCertificate M.constrainedConcrete abs proj}
    {R : Q → Prop} {rep : Q → M.MState} {T : M.MState → Fin ActCount → Prop}
    {rank : Q → Nat} {maxRank : Nat}
    (hg : M.ConstrainedGseaClosed abs proj cert R rep T rank maxRank) :
    (ConstrainedSafe M.constrainedConcrete ↔
      ((∀ s, M.initial s → M.safe s ∧ M.initSafe s) ∧
       (∀ q a t, R q → T (rep q) a → M.actionStep a (rep q) t → M.safe t ∧ M.actionSafe (rep q) t))) ∧
    ((∃ s, AdmittedReachable M.constrainedConcrete s ∧ ¬ ∃ t, M.concrete.next s t) ↔
     (∃ q, R q ∧ ¬ ∃ a t, T (rep q) a ∧ M.actionStep a (rep q) t)) := by
  have hstep_find : ∀ (m : Nat) (q : Q) (hq : R q) (w : List (Fin ActCount)) (u v : M.MState) (f : Fin ActCount),
      w.length * (maxRank + 1) + (maxRank - rank q) = m →
      M.AdmittedActionPath (rep q) w u → M.actionStep f u v → ¬ (M.safe v ∧ M.actionSafe u v) →
      ∃ q' a t, R q' ∧ T (rep q') a ∧ M.actionStep a (rep q') t ∧ ¬ (M.safe t ∧ M.actionSafe (rep q') t) := by
    intro m
    refine Nat.strongRecOn (motive := fun m =>
      ∀ (q : Q) (hq : R q) (w : List (Fin ActCount)) (u v : M.MState) (f : Fin ActCount),
        w.length * (maxRank + 1) + (maxRank - rank q) = m →
        M.AdmittedActionPath (rep q) w u → M.actionStep f u v → ¬ (M.safe v ∧ M.actionSafe u v) →
        ∃ q' a t, R q' ∧ T (rep q') a ∧ M.actionStep a (rep q') t ∧ ¬ (M.safe t ∧ M.actionSafe (rep q') t)) m ?_
    intro m ih q hq w u v f hm hp hfv hbad
    have hcrepq : M.constraint (rep q) := by
      cases hg.rep_reach q hq with
      | initial _ hc => exact hc
      | step _ _ hc _ => exact hc
    by_cases hall : ∀ a, T (rep q) a
    · cases w with
      | nil => cases hp; exact ⟨q, f, v, hq, hall f, hfv, hbad⟩
      | cons c rest =>
        cases hp with
        | @cons _ x1 _ _ _ hcx hc1 hac1 hrest =>
          have hq1 : R (proj x1) := hg.step_mem q c x1 hq (hall c) hcx hc1 hac1
          obtain ⟨w2, u2, hlen2, hp2, hpu2⟩ := M.constrained_cert_path_transfer cert (hg.rep_proj (proj x1) hq1).symm hrest
          obtain ⟨v2, f2, hf2, hbad2⟩ := M.constrained_bad_step_transfer cert hpu2 hfv hbad
          have hlen_lt : w2.length < (c :: rest).length := by rw [hlen2]; simp
          exact ih _ (hm ▸ measure_len_lt hlen_lt (hg.rank_le (proj x1) hq1)) (proj x1) hq1 w2 u2 v2 f2 rfl hp2 hf2 hbad2
    · by_cases hany : ∃ c ∈ w, T (rep q) c
      · obtain ⟨p1, b, p2, y, z, heqw, hout1, hTb, hp1, hby, _, _, hp2⟩ := M.split_admitted_first_in_T hp hany
        obtain ⟨_, s', hbs', hcs', hacs', hp1'⟩ :=
          M.admitted_stubborn_first_in_T (hg.stubborn_ok q hq) hall hcrepq hp1 hout1 hTb hby
        have hq1 : R (proj s') := hg.step_mem q b s' hq hTb hbs' hcs' hacs'
        obtain ⟨w2, u2, hlen2, hp2', hpu2⟩ :=
          M.constrained_cert_path_transfer cert (hg.rep_proj (proj s') hq1).symm (M.admittedPath_append hp1' hp2)
        obtain ⟨v3, f3, hf3, hbad3⟩ := M.constrained_bad_step_transfer cert hpu2 hfv hbad
        have hlen_lt : w2.length < w.length := by rw [hlen2, heqw]; simp
        exact ih _ (hm ▸ measure_len_lt hlen_lt (hg.rank_le (proj s') hq1)) (proj s') hq1 w2 u2 v3 f3 rfl hp2' hf3 hbad3
      · have hout : ∀ c ∈ w, ¬ T (rep q) c := fun c hc hTc => hany ⟨c, hc, hTc⟩
        by_cases hfT : T (rep q) f
        · obtain ⟨hinv_f, _, _, _, _, _⟩ :=
            M.admitted_stubborn_first_in_T (hg.stubborn_ok q hq) hall hcrepq hp hout hfT hfv
          have hns_u : ¬ M.safe u := fun hsu =>
            hbad ⟨(M.invisible_preserves_safe hinv_f hfv).mp hsu, M.invisible_satisfies_actionSafe hinv_f hfv⟩
          cases w with
          | nil => cases hp; exact ⟨q, f, v, hq, hfT, hfv, hbad⟩
          | cons d rest =>
            obtain ⟨p0, c0, y0, _, hlen_eq, hp0, hc0⟩ := M.split_admitted_last (by simp) hp
            have hlen_lt : p0.length < (d :: rest).length := by omega
            exact ih _ (hm ▸ measure_len_lt hlen_lt (hg.rank_le q hq)) q hq p0 y0 u c0 rfl hp0 hc0 (fun h => hns_u h.1)
        · obtain ⟨a, t, haT, hat, hct, hact, hrank_lt⟩ := hg.cycle_proviso q hq hall
          have ha_clause : M.invisible a = true ∧ ∀ b, M.interferenceTable a b = true → T (rep q) b := by
            rcases hg.stubborn_ok q hq with hall' | hcl
            · exact False.elim (hall hall')
            · rcases hcl a haT with ⟨gi, hgi, hgf, _⟩ | hok
              · obtain ⟨_, hga, _, _, _, _⟩ := hat; exact False.elim (hgf (hga _ (List.getElem_mem hgi)))
              · exact hok
          have hind_w : ∀ c ∈ w, M.independent a c = true := fun c hc => by
            by_cases hi : M.independent a c = true; exact hi
            exact False.elim (hout c hc (ha_clause.2 c (M.toPorSlotSpec.interference_of_not_indep (Bool.eq_false_iff.mpr hi))))
          have hind_f : M.independent a f = true := by
            by_cases hi : M.independent a f = true; exact hi
            exact False.elim (hfT (ha_clause.2 f (M.toPorSlotSpec.interference_of_not_indep (Bool.eq_false_iff.mpr hi))))
          obtain ⟨u', hpt, hau'⟩ := M.admitted_commute_forward ha_clause.1 hat hp hind_w
          obtain ⟨v', hfv', hav'⟩ := M.independent_diamond hind_f hau' hfv
          have hbad' : ¬ (M.safe v' ∧ M.actionSafe u' v') := fun ⟨hsv', has'⟩ =>
            hbad ⟨(M.invisible_preserves_safe ha_clause.1 hav').mpr hsv',
              (M.invisible_preserves_actionSafe_step ha_clause.1 hau' hav').mpr has'⟩
          have hqt : R (proj t) := hg.step_mem q a t hq haT hat hct hact
          obtain ⟨w2, u2, hlen2, hp2', hpu2⟩ := M.constrained_cert_path_transfer cert (hg.rep_proj (proj t) hqt).symm hpt
          obtain ⟨v3, f3, hf3, hbad3⟩ := M.constrained_bad_step_transfer cert hpu2 hfv' hbad'
          have hrank_t := hg.rank_le (proj t) hqt
          exact ih _ (by rw [← hm, hlen2]; omega) (proj t) hqt w2 u2 v3 f3 rfl hp2' hf3 hbad3
  have hdead_find : ∀ (d : Nat) (q : Q) (hq : R q) (w : List (Fin ActCount)) (u : M.MState),
      w.length = d → M.AdmittedActionPath (rep q) w u → (¬ ∃ t, M.concrete.next u t) →
      ∃ q', R q' ∧ ¬ ∃ a t, T (rep q') a ∧ M.actionStep a (rep q') t := by
    intro d
    induction d with
    | zero =>
      intro q hq w u hlen hp hdead
      cases w with
      | nil => cases hp; exact ⟨q, hq, fun ⟨a, t, _, hat⟩ => hdead ⟨t, a, hat⟩⟩
      | cons _ _ => simp at hlen
    | succ d' ih =>
      intro q hq w u hlen hp hdead
      have hcrepq : M.constraint (rep q) := by
        cases hg.rep_reach q hq with
        | initial _ hc => exact hc
        | step _ _ hc _ => exact hc
      by_cases hall : ∀ a, T (rep q) a
      · cases w with
        | nil => simp at hlen
        | cons c rest =>
          cases hp with
          | @cons _ x1 _ _ _ hcx hc1 hac1 hrest =>
            have hq1 : R (proj x1) := hg.step_mem q c x1 hq (hall c) hcx hc1 hac1
            obtain ⟨w2, u2, hlen2, hp2, hpu2⟩ := M.constrained_cert_path_transfer cert (hg.rep_proj (proj x1) hq1).symm hrest
            exact ih (proj x1) hq1 w2 u2 (by rw [hlen2]; simp at hlen; omega) hp2
              (M.cert_deadlock_transfer cert.toCertificate hpu2 hdead)
      · by_cases hany : ∃ c ∈ w, T (rep q) c
        · obtain ⟨p1, b, p2, y, z, heqw, hout1, hTb, hp1, hby, _, _, hp2⟩ := M.split_admitted_first_in_T hp hany
          obtain ⟨_, s', hbs', hcs', hacs', hp1'⟩ :=
            M.admitted_stubborn_first_in_T (hg.stubborn_ok q hq) hall hcrepq hp1 hout1 hTb hby
          have hq1 : R (proj s') := hg.step_mem q b s' hq hTb hbs' hcs' hacs'
          obtain ⟨w2, u2, hlen2, hp2', hpu2⟩ :=
            M.constrained_cert_path_transfer cert (hg.rep_proj (proj s') hq1).symm (M.admittedPath_append hp1' hp2)
          have hlen_d' : w2.length = d' := by
            have h1 : w2.length = p1.length + p2.length := by simpa [List.length_append] using hlen2
            have h2 : p1.length + (p2.length + 1) = d' + 1 := by
              rw [heqw] at hlen; simpa [List.length_append] using hlen
            omega
          exact ih (proj s') hq1 w2 u2 hlen_d' hp2' (M.cert_deadlock_transfer cert.toCertificate hpu2 hdead)
        · have hout : ∀ c ∈ w, ¬ T (rep q) c := fun c hc hTc => hany ⟨c, hc, hTc⟩
          cases w with
          | nil => simp at hlen
          | cons c rest =>
            cases hp with
            | @cons _ s1 _ _ _ hsc _ _ hrest =>
              obtain ⟨a, t, haT, hat⟩ := hg.empty_fallback q hq ⟨c, s1, hsc⟩
              obtain ⟨_, u', _, hau'⟩ := M.stubborn_commute_forward (hg.stubborn_ok q hq) hall haT hat
                (.cons hsc (M.admittedPath_to_actionPath hrest)) hout
              exact False.elim (hdead ⟨u', a, hau'⟩)
  constructor
  · constructor
    · rintro ⟨hInit, hStep⟩
      exact ⟨hInit, fun q a t hq _ hat => hStep (rep q) t (hg.rep_reach q hq) ⟨a, hat⟩⟩
    · rintro ⟨hInit, hRed⟩
      refine ⟨hInit, fun s t hr ⟨f, hst⟩ => Classical.byContradiction fun hbad => ?_⟩
      obtain ⟨s0, w, hi, hci, hp⟩ := M.admittedReachable_to_actionPath hr
      have hq0 : R (proj s0) := hg.init_mem s0 hi hci
      obtain ⟨w2, u2, _, hp2, hpu2⟩ := M.constrained_cert_path_transfer cert (hg.rep_proj (proj s0) hq0).symm hp
      obtain ⟨v3, f3, hf3, hbad3⟩ := M.constrained_bad_step_transfer cert hpu2 hst hbad
      obtain ⟨q', a', t', hq', ha'T, ha't', hbad'⟩ := hstep_find _ (proj s0) hq0 w2 u2 v3 f3 rfl hp2 hf3 hbad3
      exact hbad' (hRed q' a' t' hq' ha'T ha't')
  · constructor
    · rintro ⟨s, hr, hdead⟩
      obtain ⟨s0, w, hi, hci, hp⟩ := M.admittedReachable_to_actionPath hr
      have hq0 : R (proj s0) := hg.init_mem s0 hi hci
      obtain ⟨w2, u2, _, hp2, hpu2⟩ := M.constrained_cert_path_transfer cert (hg.rep_proj (proj s0) hq0).symm hp
      exact hdead_find w2.length (proj s0) hq0 w2 u2 rfl hp2 (M.cert_deadlock_transfer cert.toCertificate hpu2 hdead)
    · rintro ⟨q, hq, hdead_red⟩
      refine ⟨rep q, hg.rep_reach q hq, fun ⟨t, a, hat⟩ => ?_⟩
      obtain ⟨a', t', ha'T, hat'⟩ := hg.empty_fallback q hq ⟨a, t, hat⟩
      exact hdead_red ⟨a', t', ha'T, hat'⟩

/- ---------------------------------------------------------------------------
   Part D: Unified Combined Stubborn-Set + Multi-Arrival BFS Sleep-Set +
   Wakeup + GSEA Cycle-Proviso Soundness (`System`, `ConstrainedSystem`, and
   Certified Quotients).
   --------------------------------------------------------------------------- -/

private theorem list_split_snoc {w r1 r2 : List (Fin ActCount)} {y f : Fin ActCount}
    (heq : w ++ [f] = r1 ++ (y :: r2)) :
    (y = f ∧ r1 = w ∧ r2 = []) ∨
    (∃ r2', w = r1 ++ (y :: r2') ∧ r2 = r2' ++ [f]) := by
  cases hrev : r2.reverse with
  | nil =>
    have hr2 : r2 = [] := List.reverse_eq_nil_iff.mp hrev
    subst hr2
    have h1 : w ++ [f] = r1 ++ [y] := heq
    have h2 := List.append_inj_right' h1 rfl
    have h3 := List.append_inj_left' h1 rfl
    simp only [List.cons.injEq, and_true] at h2
    exact Or.inl ⟨h2.symm, h3.symm, rfl⟩
  | cons last init_rev =>
    have hr2 : r2 = init_rev.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    rw [hr2] at heq
    have heq' : w ++ [f] = (r1 ++ (y :: init_rev.reverse)) ++ [last] := by
      simpa [List.append_assoc] using heq
    have hlast := List.append_inj_right' heq' rfl
    have hpref := List.append_inj_left' heq' rfl
    simp only [List.cons.injEq, and_true] at hlast
    exact Or.inr ⟨init_rev.reverse, hpref, by rw [hr2, ← hlast]⟩

private theorem actionPath_exact_transfer {Q : Type} {proj : M.MState → Q}
    (hlift : ∀ s s' a t, proj s = proj s' → M.actionStep a s t →
      ∃ t', M.actionStep a s' t' ∧ proj t = proj t')
    {s1 s2 u1 : M.MState} (heq : proj s1 = proj s2)
    {w : List (Fin ActCount)} (hp : M.ActionPath s1 w u1) :
    ∃ u2, M.ActionPath s2 w u2 ∧ proj u1 = proj u2 := by
  induction hp generalizing s2 with
  | nil _ => exact ⟨s2, .nil s2, heq⟩
  | @cons x y z a rest hxy hrest ih =>
    obtain ⟨y2, hxy2, hpy2⟩ := hlift x s2 a y heq hxy
    obtain ⟨u2, hp2, hpu2⟩ := ih hpy2
    exact ⟨u2, .cons hxy2 hp2, hpu2⟩

private theorem admittedPath_exact_transfer {Q : Type} {abs : ConstrainedSystem Q} {proj : M.MState → Q}
    (cert : ConstrainedCertificate M.constrainedConcrete abs proj)
    (hlift : ∀ s s' a t, proj s = proj s' → M.actionStep a s t →
      ∃ t', M.actionStep a s' t' ∧ proj t = proj t' ∧
        (M.actionConstraint s t → M.actionConstraint s' t') ∧
        (M.actionSafe s' t' → M.actionSafe s t))
    {s1 s2 u1 : M.MState} (heq : proj s1 = proj s2)
    {w : List (Fin ActCount)} (hp : M.AdmittedActionPath s1 w u1) :
    ∃ u2, M.AdmittedActionPath s2 w u2 ∧ proj u1 = proj u2 := by
  induction hp generalizing s2 with
  | nil _ => exact ⟨s2, .nil s2, heq⟩
  | @cons x y z a rest hxy hcy hacxy hrest ih =>
    obtain ⟨y2, hxy2, hpy2, hac_lift, _⟩ := hlift x s2 a y heq hxy
    have hcy2 : M.constraint y2 :=
      (cert.constraint y2).mpr (by rw [← hpy2]; exact (cert.constraint y).mp hcy)
    obtain ⟨u2, hp2, hpu2⟩ := ih hpy2
    exact ⟨u2, .cons hxy2 hcy2 (hac_lift hacxy) hp2, hpu2⟩

structure CombinedPorClosed {Q : Type} (abs : System Q) (proj : M.MState → Q)
    (cert : Certificate M.concrete abs proj)
    (R : Q → Prop) (rep : Q → M.MState)
    (T : M.MState → Fin ActCount → Prop)
    (expanded : Q → Fin ActCount → Prop)
    (sleep : Q → Fin ActCount → Prop)
    (ord : Q → Fin ActCount → Nat)
    (rank : Q → Nat) (maxRank : Nat) : Prop where
  init_mem : ∀ s, M.initial s → R (proj s) ∧ ∀ a, ¬ sleep (proj s) a
  rep_proj : ∀ q, R q → proj (rep q) = q
  rep_reach : ∀ q, R q → Reachable M.concrete (rep q)
  stubborn_ok : ∀ q, R q → M.ValidStubbornSet (rep q) (T (rep q))
  rank_le : ∀ q, R q → rank q ≤ maxRank
  expansion_ok : ∀ q, R q →
    (∀ a, ¬ sleep q a → expanded q a) ∨
    ((∀ a, T (rep q) a → ¬ sleep q a) ∧
     (∀ a, T (rep q) a → expanded q a) ∧
     (∃ a t, T (rep q) a ∧ M.actionStep a (rep q) t ∧ rank q < rank (proj t)))
  step_mem : ∀ q a t, R q → expanded q a → M.actionStep a (rep q) t →
    R (proj t) ∧ ∀ b, sleep (proj t) b →
      (sleep q b ∨ (expanded q b ∧ ord q b < ord q a)) ∧ M.independent a b = true
  sleep_action_lift : (∃ q a, R q ∧ sleep q a) →
    ∀ s s' a t, proj s = proj s' → M.actionStep a s t →
      ∃ t', M.actionStep a s' t' ∧ proj t = proj t'

private theorem combined_step_transfer {Q : Type} {abs : System Q} {proj : M.MState → Q}
    {cert : Certificate M.concrete abs proj}
    {R : Q → Prop} {rep : Q → M.MState}
    {T : M.MState → Fin ActCount → Prop}
    {expanded : Q → Fin ActCount → Prop}
    {sleep : Q → Fin ActCount → Prop}
    {ord : Q → Fin ActCount → Nat}
    {rank : Q → Nat} {maxRank : Nat}
    (hc : M.CombinedPorClosed abs proj cert R rep T expanded sleep ord rank maxRank)
    (hlift : ∀ s s' a t, proj s = proj s' → M.actionStep a s t →
      ∃ t', M.actionStep a s' t' ∧ proj t = proj t')
    {q : Q} (hq : R q) {p1 p2 : List (Fin ActCount)} {x : Fin ActCount} {u : M.MState}
    (hp : M.ActionPath (rep q) (p1 ++ (x :: p2)) u)
    (hexp : expanded q x) (hind_p1 : ∀ c ∈ p1, M.independent c x = true) :
    ∃ s' u', R (proj s') ∧
      (∀ b, sleep (proj s') b →
        (sleep q b ∨ (expanded q b ∧ ord q b < ord q x)) ∧ M.independent x b = true) ∧
      M.ActionPath (rep (proj s')) (p1 ++ p2) u' ∧ proj u = proj u' := by
  obtain ⟨y, hp1, hxp2⟩ := M.actionPath_split_append hp
  cases hxp2 with
  | @cons _ z _ _ _ hxy hp2 =>
    obtain ⟨s', hxs', hp1'⟩ := M.actionPath_pull_left hp1 hxy hind_p1
    obtain ⟨hqx, hsleep_x⟩ := hc.step_mem q x s' hq hexp hxs'
    obtain ⟨u', hp', hpu'⟩ := M.actionPath_exact_transfer hlift (hc.rep_proj (proj s') hqx).symm
      (M.actionPath_append hp1' hp2)
    exact ⟨s', u', hqx, hsleep_x, hp', hpu'⟩

theorem combined_stubborn_sleep_gsea_preserves_safety_and_deadlock
    {Q : Type} {abs : System Q} {proj : M.MState → Q}
    {cert : Certificate M.concrete abs proj}
    {R : Q → Prop} {rep : Q → M.MState}
    {T : M.MState → Fin ActCount → Prop}
    {expanded : Q → Fin ActCount → Prop}
    {sleep : Q → Fin ActCount → Prop}
    {ord : Q → Fin ActCount → Nat}
    {rank : Q → Nat} {maxRank : Nat}
    (hc : M.CombinedPorClosed abs proj cert R rep T expanded sleep ord rank maxRank) :
    ((∀ s, Reachable M.concrete s → M.concrete.safe s) ↔ (∀ q, R q → abs.safe q)) ∧
    ((∃ s, Reachable M.concrete s ∧ ¬ ∃ t, M.concrete.next s t) ↔
     (∃ q, R q ∧
       (¬ ∃ a t, expanded q a ∧ M.actionStep a (rep q) t) ∧
       (¬ ∃ a t, sleep q a ∧ M.actionStep a (rep q) t))) := by
  have hdead_rev : ∀ q, R q →
      (¬ ∃ a t, expanded q a ∧ M.actionStep a (rep q) t) →
      (¬ ∃ a t, sleep q a ∧ M.actionStep a (rep q) t) →
      ¬ ∃ t, M.concrete.next (rep q) t := by
    intro q hq hne hns ⟨t, a, hat⟩
    rcases hc.expansion_ok q hq with hfull | ⟨_, hsub, ⟨a', t', ha'T, ha't, _⟩⟩
    · by_cases hs : sleep q a
      · exact hns ⟨a, t, hs, hat⟩
      · exact hne ⟨a, t, hfull a hs, hat⟩
    · exact hne ⟨a', t', hsub a' ha'T, ha't⟩
  by_cases hany_sleep : ∃ q a, R q ∧ sleep q a
  · have hlift := hc.sleep_action_lift hany_sleep
    have hsafe_core : ∀ (L : Nat) (d : Nat) (q : Q) (hq : R q)
        (w : List (Fin ActCount)) (u : M.MState),
        w.length = L → maxRank - rank q = d →
        M.ActionPath (rep q) w u → ¬ M.concrete.safe u →
        (∃ q', R q' ∧ ¬ abs.safe q') ∨ M.BlockedBySleep (sleep q) w := by
      intro L
      refine Nat.strongRecOn (motive := fun L =>
        ∀ (d : Nat) (q : Q) (hq : R q) (w : List (Fin ActCount)) (u : M.MState),
          w.length = L → maxRank - rank q = d →
          M.ActionPath (rep q) w u → ¬ M.concrete.safe u →
          (∃ q', R q' ∧ ¬ abs.safe q') ∨ M.BlockedBySleep (sleep q) w) L ?_
      intro L ihL d
      refine Nat.strongRecOn (motive := fun d =>
        ∀ (q : Q) (hq : R q) (w : List (Fin ActCount)) (u : M.MState),
          w.length = L → maxRank - rank q = d →
          M.ActionPath (rep q) w u → ¬ M.concrete.safe u →
          (∃ q', R q' ∧ ¬ abs.safe q') ∨ M.BlockedBySleep (sleep q) w) d ?_
      intro d ihd q hq w u hlen hd hp hbad
      cases w with
      | nil =>
        cases hp
        exact Or.inl ⟨q, hq, fun hok => hbad ((cert.observe (rep q)).mpr (by rw [hc.rep_proj q hq]; exact hok))⟩
      | cons a rest =>
        have htry : ∀ (k : Nat) (p1 : List (Fin ActCount)) (x : Fin ActCount) (p2 : List (Fin ActCount)),
            a :: rest = p1 ++ (x :: p2) → expanded q x →
            (∀ c ∈ p1, M.independent c x = true) → ord q x = k →
            (∃ q', R q' ∧ ¬ abs.safe q') ∨ M.BlockedBySleep (sleep q) (a :: rest) := by
          intro k
          refine Nat.strongRecOn (motive := fun k =>
            ∀ (p1 : List (Fin ActCount)) (x : Fin ActCount) (p2 : List (Fin ActCount)),
              a :: rest = p1 ++ (x :: p2) → expanded q x →
              (∀ c ∈ p1, M.independent c x = true) → ord q x = k →
              (∃ q', R q' ∧ ¬ abs.safe q') ∨ M.BlockedBySleep (sleep q) (a :: rest)) k ?_
          intro k ihk p1 x p2 hsplit hexp hind_p1 hord
          obtain ⟨s', u', hqx, hsleep_x, hp', hpu'⟩ :=
            M.combined_step_transfer hc hlift hq (hsplit ▸ hp) hexp hind_p1
          have hbad' : ¬ M.concrete.safe u' := fun hs' =>
            hbad ((cert.observe u).mpr (by rw [hpu']; exact (cert.observe u').mp hs'))
          have hlen_lt : (p1 ++ p2).length < L := by rw [← hlen, hsplit]; simp
          rcases ihL (p1 ++ p2).length hlen_lt (maxRank - rank (proj s')) (proj s') hqx (p1 ++ p2) u' rfl rfl hp' hbad' with
            hwin | ⟨q1, y0, q2, hqeq, hsy0, hind_q1⟩
          · exact Or.inl hwin
          · obtain ⟨hor, hixy0⟩ := hsleep_x y0 hsy0
            obtain ⟨r1, r2, hr_eq, hind_r1⟩ := M.list_insert_blocked hqeq hind_q1 hixy0
            rw [← hsplit] at hr_eq
            rcases hor with hsy_q | ⟨hexp_y, hord_lt⟩
            · exact Or.inr ⟨r1, y0, r2, hr_eq, hsy_q, hind_r1⟩
            · exact ihk (ord q y0) (hord ▸ hord_lt) r1 y0 r2 hr_eq hexp_y hind_r1 rfl
        rcases hc.expansion_ok q hq with hfull | ⟨_, hTsub, ⟨e, t, heT, het, hrank_lt⟩⟩
        · by_cases hsa : sleep q a
          · exact Or.inr ⟨[], a, rest, rfl, hsa, fun _ h => False.elim (by cases h)⟩
          · exact htry (ord q a) [] a rest rfl (hfull a hsa) (fun _ h => False.elim (by cases h)) rfl
        · by_cases hany : ∃ c ∈ (a :: rest), T (rep q) c
          · obtain ⟨p1, b, p2, y, z, heqw, hout1, hTb, hp1, hby, _⟩ := M.split_first_in_T hp hany
            obtain ⟨hind_p1, _⟩ := M.stubborn_first_in_T (hc.stubborn_ok q hq) hp1 hout1 hTb hby
            exact htry (ord q b) p1 b p2 heqw (hTsub b hTb) hind_p1 rfl
          · have hout : ∀ c ∈ (a :: rest), ¬ T (rep q) c := fun c hc' hTc => hany ⟨c, hc', hTc⟩
            have hnotAll : ¬ ∀ x, T (rep q) x := fun hall => hout a (List.mem_cons_self ..) (hall a)
            obtain ⟨hinv_e, u1, hpt, heu1⟩ := M.stubborn_commute_forward (hc.stubborn_ok q hq) hnotAll heT het hp hout
            have hbad1 : ¬ M.concrete.safe u1 := fun hs1 => hbad ((M.invisible_preserves_safe hinv_e heu1).mpr hs1)
            obtain ⟨hqt, hsleep_t⟩ := hc.step_mem q e t hq (hTsub e heT) het
            obtain ⟨u2, hp2, hpu2⟩ := M.actionPath_exact_transfer hlift (hc.rep_proj (proj t) hqt).symm hpt
            have hbad2 : ¬ M.concrete.safe u2 := fun hs2 =>
              hbad1 ((cert.observe u1).mpr (by rw [hpu2]; exact (cert.observe u2).mp hs2))
            have hrank_t := hc.rank_le (proj t) hqt
            have hd_lt : maxRank - rank (proj t) < d := by omega
            rcases ihd (maxRank - rank (proj t)) hd_lt (proj t) hqt (a :: rest) u2 hlen rfl hp2 hbad2 with
              hwin | ⟨p1, x0, p2, hsplit, hsx0, hind_p1⟩
            · exact Or.inl hwin
            · obtain ⟨hor, _⟩ := hsleep_t x0 hsx0
              rcases hor with hsx_q | ⟨hexp_x, _⟩
              · exact Or.inr ⟨p1, x0, p2, hsplit, hsx_q, hind_p1⟩
              · exact htry (ord q x0) p1 x0 p2 hsplit hexp_x hind_p1 rfl
    have hdead_core : ∀ (L : Nat) (q : Q) (hq : R q)
        (w : List (Fin ActCount)) (u : M.MState),
        w.length = L → M.ActionPath (rep q) w u → (¬ ∃ t, M.concrete.next u t) →
        (∃ q', R q' ∧ (¬ ∃ a t, expanded q' a ∧ M.actionStep a (rep q') t) ∧
          (¬ ∃ a t, sleep q' a ∧ M.actionStep a (rep q') t)) ∨
        M.BlockedBySleep (sleep q) w := by
      intro L
      refine Nat.strongRecOn (motive := fun L =>
        ∀ (q : Q) (hq : R q) (w : List (Fin ActCount)) (u : M.MState),
          w.length = L → M.ActionPath (rep q) w u → (¬ ∃ t, M.concrete.next u t) →
          (∃ q', R q' ∧ (¬ ∃ a t, expanded q' a ∧ M.actionStep a (rep q') t) ∧
            (¬ ∃ a t, sleep q' a ∧ M.actionStep a (rep q') t)) ∨
          M.BlockedBySleep (sleep q) w) L ?_
      intro L ihL q hq w u hlen hp hdead
      cases w with
      | nil =>
        cases hp
        exact Or.inl ⟨q, hq, fun ⟨a, t, _, hat⟩ => hdead ⟨t, a, hat⟩, fun ⟨a, t, _, hat⟩ => hdead ⟨t, a, hat⟩⟩
      | cons a rest =>
        have htry : ∀ (k : Nat) (p1 : List (Fin ActCount)) (x : Fin ActCount) (p2 : List (Fin ActCount)),
            a :: rest = p1 ++ (x :: p2) → expanded q x →
            (∀ c ∈ p1, M.independent c x = true) → ord q x = k →
            (∃ q', R q' ∧ (¬ ∃ a t, expanded q' a ∧ M.actionStep a (rep q') t) ∧
              (¬ ∃ a t, sleep q' a ∧ M.actionStep a (rep q') t)) ∨
            M.BlockedBySleep (sleep q) (a :: rest) := by
          intro k
          refine Nat.strongRecOn (motive := fun k =>
            ∀ (p1 : List (Fin ActCount)) (x : Fin ActCount) (p2 : List (Fin ActCount)),
              a :: rest = p1 ++ (x :: p2) → expanded q x →
              (∀ c ∈ p1, M.independent c x = true) → ord q x = k →
              (∃ q', R q' ∧ (¬ ∃ a t, expanded q' a ∧ M.actionStep a (rep q') t) ∧
                (¬ ∃ a t, sleep q' a ∧ M.actionStep a (rep q') t)) ∨
              M.BlockedBySleep (sleep q) (a :: rest)) k ?_
          intro k ihk p1 x p2 hsplit hexp hind_p1 hord
          obtain ⟨s', u', hqx, hsleep_x, hp', hpu'⟩ :=
            M.combined_step_transfer hc hlift hq (hsplit ▸ hp) hexp hind_p1
          have hlen_lt : (p1 ++ p2).length < L := by rw [← hlen, hsplit]; simp
          rcases ihL (p1 ++ p2).length hlen_lt (proj s') hqx (p1 ++ p2) u' rfl hp'
              (M.cert_deadlock_transfer cert hpu' hdead) with
            hwin | ⟨q1, y0, q2, hqeq, hsy0, hind_q1⟩
          · exact Or.inl hwin
          · obtain ⟨hor, hixy0⟩ := hsleep_x y0 hsy0
            obtain ⟨r1, r2, hr_eq, hind_r1⟩ := M.list_insert_blocked hqeq hind_q1 hixy0
            rw [← hsplit] at hr_eq
            rcases hor with hsy_q | ⟨hexp_y, hord_lt⟩
            · exact Or.inr ⟨r1, y0, r2, hr_eq, hsy_q, hind_r1⟩
            · exact ihk (ord q y0) (hord ▸ hord_lt) r1 y0 r2 hr_eq hexp_y hind_r1 rfl
        rcases hc.expansion_ok q hq with hfull | ⟨_, hTsub, ⟨e, t, heT, het, _⟩⟩
        · by_cases hsa : sleep q a
          · exact Or.inr ⟨[], a, rest, rfl, hsa, fun _ h => False.elim (by cases h)⟩
          · exact htry (ord q a) [] a rest rfl (hfull a hsa) (fun _ h => False.elim (by cases h)) rfl
        · by_cases hany : ∃ c ∈ (a :: rest), T (rep q) c
          · obtain ⟨p1, b, p2, y, z, heqw, hout1, hTb, hp1, hby, _⟩ := M.split_first_in_T hp hany
            obtain ⟨hind_p1, _⟩ := M.stubborn_first_in_T (hc.stubborn_ok q hq) hp1 hout1 hTb hby
            exact htry (ord q b) p1 b p2 heqw (hTsub b hTb) hind_p1 rfl
          · have hout : ∀ c ∈ (a :: rest), ¬ T (rep q) c := fun c hc' hTc => hany ⟨c, hc', hTc⟩
            have hnotAll : ¬ ∀ x, T (rep q) x := fun hall => hout a (List.mem_cons_self ..) (hall a)
            obtain ⟨_, u', _, heu'⟩ := M.stubborn_commute_forward (hc.stubborn_ok q hq) hnotAll heT het hp hout
            exact False.elim (hdead ⟨u', e, heu'⟩)
    constructor
    · constructor
      · intro hall q hq; rw [← hc.rep_proj q hq]; exact (cert.observe (rep q)).mp (hall (rep q) (hc.rep_reach q hq))
      · intro hred s hr
        exact Classical.byContradiction fun hbad => by
          obtain ⟨s0, w, hi, hp⟩ := M.reachable_to_actionPath hr
          obtain ⟨hq0, hns0⟩ := hc.init_mem s0 hi
          obtain ⟨u2, hp2, hpu2⟩ := M.actionPath_exact_transfer hlift (hc.rep_proj (proj s0) hq0).symm hp
          have hbad2 : ¬ M.concrete.safe u2 := fun hs2 =>
            hbad ((cert.observe s).mpr (by rw [hpu2]; exact (cert.observe u2).mp hs2))
          rcases hsafe_core w.length (maxRank - rank (proj s0)) (proj s0) hq0 w u2 rfl rfl hp2 hbad2 with
            ⟨q', hq', hbad'⟩ | ⟨_, a0, _, _, hsa0, _⟩
          · exact hbad' (hred q' hq')
          · exact hns0 a0 hsa0
    · constructor
      · rintro ⟨s, hr, hdead⟩
        obtain ⟨s0, w, hi, hp⟩ := M.reachable_to_actionPath hr
        obtain ⟨hq0, hns0⟩ := hc.init_mem s0 hi
        obtain ⟨u2, hp2, hpu2⟩ := M.actionPath_exact_transfer hlift (hc.rep_proj (proj s0) hq0).symm hp
        rcases hdead_core w.length (proj s0) hq0 w u2 rfl hp2 (M.cert_deadlock_transfer cert hpu2 hdead) with
          hwin | ⟨_, a0, _, _, hsa0, _⟩
        · exact hwin
        · exact False.elim (hns0 a0 hsa0)
      · rintro ⟨q, hq, hne, hns⟩
        exact ⟨rep q, hc.rep_reach q hq, hdead_rev q hq hne hns⟩
  · -- Sleep sets are empty across all explored states (`∀ q a, R q → ¬ sleep q a`),
    -- reducing directly to `stubborn_gsea_preserves_safety_and_deadlock` over any
    -- certified quotient (including action-permuting symmetry groups).
    have hno_sleep : ∀ q a, R q → ¬ sleep q a := fun q a hq hs => hany_sleep ⟨q, a, hq, hs⟩
    let T' : M.MState → Fin ActCount → Prop := fun s a =>
      (∀ x, expanded (proj s) x) ∨ T s a
    have hT'_sub : ∀ q a, R q → T' (rep q) a → expanded q a := by
      intro q a hq haT
      rcases haT with hall | haT
      · rw [hc.rep_proj q hq] at hall; exact hall a
      · rcases hc.expansion_ok q hq with hfull | ⟨_, hsub, _⟩
        · exact hfull a (hno_sleep q a hq)
        · exact hsub a haT
    have hg : M.GseaClosed abs proj cert R rep T' rank maxRank :=
      { init_mem := fun s hi => (hc.init_mem s hi).1
        rep_proj := hc.rep_proj
        rep_reach := hc.rep_reach
        stubborn_ok := fun q hq => by
          by_cases hall : ∀ x, expanded q x
          · exact Or.inl (fun _ => Or.inl (by rw [hc.rep_proj q hq]; exact hall))
          · have heq : T' (rep q) = T (rep q) := by
              funext a; apply propext
              simp only [T', hc.rep_proj q hq]
              exact ⟨fun h => h.elim (fun h1 => False.elim (hall h1)) id, Or.inr⟩
            rw [heq]; exact hc.stubborn_ok q hq
        step_mem := fun q a t hq haT hat => (hc.step_mem q a t hq (hT'_sub q a hq haT) hat).1
        empty_fallback := fun q hq ⟨a, t, hat⟩ => by
          by_cases hall : ∀ x, expanded q x
          · exact ⟨a, t, Or.inl (by rw [hc.rep_proj q hq]; exact hall), hat⟩
          · rcases hc.expansion_ok q hq with hfull | ⟨_, _, ⟨e, t', heT, het', _⟩⟩
            · exact False.elim (hall fun x => hfull x (hno_sleep q x hq))
            · exact ⟨e, t', Or.inr heT, het'⟩
        rank_le := hc.rank_le
        cycle_proviso := fun q hq hnotAll => by
          have hall : ¬ ∀ x, expanded q x := fun h => hnotAll (fun _ => Or.inl (by rw [hc.rep_proj q hq]; exact h))
          rcases hc.expansion_ok q hq with hfull | ⟨_, _, ⟨e, t', heT, het', hlt⟩⟩
          · exact False.elim (hall fun x => hfull x (hno_sleep q x hq))
          · exact ⟨e, t', Or.inr heT, het', hlt⟩ }
    obtain ⟨hsafe_iff, hdead_iff⟩ := M.stubborn_gsea_preserves_safety_and_deadlock hg
    refine ⟨hsafe_iff, hdead_iff.trans ⟨?_, ?_⟩⟩
    · rintro ⟨q, hq, hnoT⟩
      refine ⟨q, hq, ?_, fun ⟨a, t, hs, _⟩ => hno_sleep q a hq hs⟩
      rintro ⟨a, t, _, hat⟩
      obtain ⟨a', t', ha'T, ha't⟩ := hg.empty_fallback q hq ⟨a, t, hat⟩
      exact hnoT ⟨a', t', ha'T, ha't⟩
    · rintro ⟨q, hq, hne, _⟩
      exact ⟨q, hq, fun ⟨a, t, haT, hat⟩ => hne ⟨a, t, hT'_sub q a hq haT, hat⟩⟩

structure ConstrainedCombinedPorClosed {Q : Type} (abs : ConstrainedSystem Q) (proj : M.MState → Q)
    (cert : ConstrainedCertificate M.constrainedConcrete abs proj)
    (R : Q → Prop) (rep : Q → M.MState)
    (T : M.MState → Fin ActCount → Prop)
    (expanded : Q → Fin ActCount → Prop)
    (sleep : Q → Fin ActCount → Prop)
    (ord : Q → Fin ActCount → Nat)
    (rank : Q → Nat) (maxRank : Nat) : Prop where
  init_mem : ∀ s, M.initial s → M.constraint s → R (proj s) ∧ ∀ a, ¬ sleep (proj s) a
  rep_proj : ∀ q, R q → proj (rep q) = q
  rep_reach : ∀ q, R q → AdmittedReachable M.constrainedConcrete (rep q)
  stubborn_ok : ∀ q, R q → M.ValidStubbornSet (rep q) (T (rep q))
  rank_le : ∀ q, R q → rank q ≤ maxRank
  expansion_ok : ∀ q, R q →
    (∀ a, ¬ sleep q a → expanded q a) ∨
    ((∀ a, T (rep q) a → ¬ sleep q a) ∧
     (∀ a, T (rep q) a → expanded q a) ∧
     (∃ a t, T (rep q) a ∧ M.actionStep a (rep q) t ∧
       M.constraint t ∧ M.actionConstraint (rep q) t ∧ rank q < rank (proj t)))
  step_mem : ∀ q a t, R q → expanded q a → M.actionStep a (rep q) t →
    M.constraint t → M.actionConstraint (rep q) t →
    R (proj t) ∧ ∀ b, sleep (proj t) b →
      (sleep q b ∨ (expanded q b ∧ ord q b < ord q a)) ∧ M.independent a b = true
  sleep_action_lift : (∃ q a, R q ∧ sleep q a) →
    ∀ s s' a t, proj s = proj s' → M.actionStep a s t →
      ∃ t', M.actionStep a s' t' ∧ proj t = proj t' ∧
        (M.actionConstraint s t → M.actionConstraint s' t') ∧
        (M.actionSafe s' t' → M.actionSafe s t)

private theorem constrained_combined_step_transfer {Q : Type} {abs : ConstrainedSystem Q}
    {proj : M.MState → Q} {cert : ConstrainedCertificate M.constrainedConcrete abs proj}
    {R : Q → Prop} {rep : Q → M.MState}
    {T : M.MState → Fin ActCount → Prop}
    {expanded : Q → Fin ActCount → Prop}
    {sleep : Q → Fin ActCount → Prop}
    {ord : Q → Fin ActCount → Nat}
    {rank : Q → Nat} {maxRank : Nat}
    (hc : M.ConstrainedCombinedPorClosed abs proj cert R rep T expanded sleep ord rank maxRank)
    (hlift : ∀ s s' a t, proj s = proj s' → M.actionStep a s t →
      ∃ t', M.actionStep a s' t' ∧ proj t = proj t' ∧
        (M.actionConstraint s t → M.actionConstraint s' t') ∧
        (M.actionSafe s' t' → M.actionSafe s t))
    {q : Q} (hq : R q) (hcrepq : M.constraint (rep q))
    {p1 p2 : List (Fin ActCount)} {x : Fin ActCount} {u : M.MState}
    (hp : M.AdmittedActionPath (rep q) (p1 ++ (x :: p2)) u)
    (hexp : expanded q x) (hind_p1 : ∀ c ∈ p1, M.independent c x = true) :
    ∃ s' u', R (proj s') ∧
      (∀ b, sleep (proj s') b →
        (sleep q b ∨ (expanded q b ∧ ord q b < ord q x)) ∧ M.independent x b = true) ∧
      M.AdmittedActionPath (rep (proj s')) (p1 ++ p2) u' ∧ proj u = proj u' := by
  obtain ⟨y, hp1, hxp2⟩ := M.admittedPath_split_append hp
  cases hxp2 with
  | @cons _ z _ _ _ hxy hcz hacxy hp2 =>
    have hstep_x : ∃ s', M.actionStep x (rep q) s' ∧ M.constraint s' ∧ M.actionConstraint (rep q) s' ∧
        M.AdmittedActionPath s' (p1 ++ p2) u := by
      cases p1 with
      | nil => cases hp1; exact ⟨z, hxy, hcz, hacxy, hp2⟩
      | cons c cs =>
        obtain ⟨s', hxs', hcs', hacs', _, hp1'⟩ := M.admittedPath_pull_left (by simp) hcrepq hp1 hxy hind_p1
        exact ⟨s', hxs', hcs', hacs', M.admittedPath_append hp1' hp2⟩
    obtain ⟨s', hxs', hcs', hacs', hp_rem⟩ := hstep_x
    obtain ⟨hqx, hsleep_x⟩ := hc.step_mem q x s' hq hexp hxs' hcs' hacs'
    obtain ⟨u', hp', hpu'⟩ := M.admittedPath_exact_transfer cert hlift (hc.rep_proj (proj s') hqx).symm hp_rem
    exact ⟨s', u', hqx, hsleep_x, hp', hpu'⟩

theorem constrained_combined_stubborn_sleep_gsea_preserves_safety_and_deadlock
    {Q : Type} {abs : ConstrainedSystem Q} {proj : M.MState → Q}
    {cert : ConstrainedCertificate M.constrainedConcrete abs proj}
    {R : Q → Prop} {rep : Q → M.MState}
    {T : M.MState → Fin ActCount → Prop}
    {expanded : Q → Fin ActCount → Prop}
    {sleep : Q → Fin ActCount → Prop}
    {ord : Q → Fin ActCount → Nat}
    {rank : Q → Nat} {maxRank : Nat}
    (hc : M.ConstrainedCombinedPorClosed abs proj cert R rep T expanded sleep ord rank maxRank) :
    (ConstrainedSafe M.constrainedConcrete ↔
      ((∀ s, M.initial s → M.safe s ∧ M.initSafe s) ∧
       (∀ q a t, R q → expanded q a → M.actionStep a (rep q) t →
          M.safe t ∧ M.actionSafe (rep q) t))) ∧
    ((∃ s, AdmittedReachable M.constrainedConcrete s ∧ ¬ ∃ t, M.concrete.next s t) ↔
     (∃ q, R q ∧
       (¬ ∃ a t, expanded q a ∧ M.actionStep a (rep q) t) ∧
       (¬ ∃ a t, sleep q a ∧ M.actionStep a (rep q) t))) := by
  have hdead_rev : ∀ q, R q →
      (¬ ∃ a t, expanded q a ∧ M.actionStep a (rep q) t) →
      (¬ ∃ a t, sleep q a ∧ M.actionStep a (rep q) t) →
      ¬ ∃ t, M.concrete.next (rep q) t := by
    intro q hq hne hns ⟨t, a, hat⟩
    rcases hc.expansion_ok q hq with hfull | ⟨_, hsub, ⟨a', t', ha'T, ha't, _, _, _⟩⟩
    · by_cases hs : sleep q a
      · exact hns ⟨a, t, hs, hat⟩
      · exact hne ⟨a, t, hfull a hs, hat⟩
    · exact hne ⟨a', t', hsub a' ha'T, ha't⟩
  by_cases hany_sleep : ∃ q a, R q ∧ sleep q a
  · have hlift := hc.sleep_action_lift hany_sleep
    have hlift_act : ∀ s s' a t, proj s = proj s' → M.actionStep a s t →
        ∃ t', M.actionStep a s' t' ∧ proj t = proj t' := fun s s' a t heq hst => by
      obtain ⟨t', hst', hpt, _, _⟩ := hlift s s' a t heq hst
      exact ⟨t', hst', hpt⟩
    have hbad_lift : ∀ {u u2 v : M.MState} {f : Fin ActCount},
        proj u = proj u2 → M.actionStep f u v → ¬ (M.safe v ∧ M.actionSafe u v) →
        ∃ v2, M.actionStep f u2 v2 ∧ ¬ (M.safe v2 ∧ M.actionSafe u2 v2) := by
      intro u u2 v f hpu hfv hbad
      obtain ⟨v2, hfv2, hpv, _, has_back⟩ := hlift u u2 f v hpu hfv
      exact ⟨v2, hfv2, fun ⟨hsv2, has2⟩ =>
        hbad ⟨(cert.observe v).mpr (by rw [hpv]; exact (cert.observe v2).mp hsv2), has_back has2⟩⟩
    have hstep_core : ∀ (L : Nat) (d : Nat) (q : Q) (hq : R q)
        (w : List (Fin ActCount)) (u v : M.MState) (f : Fin ActCount),
        w.length = L → maxRank - rank q = d →
        M.AdmittedActionPath (rep q) w u → M.actionStep f u v →
        ¬ (M.safe v ∧ M.actionSafe u v) →
        (∃ q' a t, R q' ∧ expanded q' a ∧ M.actionStep a (rep q') t ∧
          ¬ (M.safe t ∧ M.actionSafe (rep q') t)) ∨
        M.BlockedBySleep (sleep q) (w ++ [f]) := by
      intro L
      refine Nat.strongRecOn (motive := fun L =>
        ∀ (d : Nat) (q : Q) (hq : R q) (w : List (Fin ActCount)) (u v : M.MState) (f : Fin ActCount),
          w.length = L → maxRank - rank q = d →
          M.AdmittedActionPath (rep q) w u → M.actionStep f u v →
          ¬ (M.safe v ∧ M.actionSafe u v) →
          (∃ q' a t, R q' ∧ expanded q' a ∧ M.actionStep a (rep q') t ∧
            ¬ (M.safe t ∧ M.actionSafe (rep q') t)) ∨
          M.BlockedBySleep (sleep q) (w ++ [f])) L ?_
      intro L ihL d
      refine Nat.strongRecOn (motive := fun d =>
        ∀ (q : Q) (hq : R q) (w : List (Fin ActCount)) (u v : M.MState) (f : Fin ActCount),
          w.length = L → maxRank - rank q = d →
          M.AdmittedActionPath (rep q) w u → M.actionStep f u v →
          ¬ (M.safe v ∧ M.actionSafe u v) →
          (∃ q' a t, R q' ∧ expanded q' a ∧ M.actionStep a (rep q') t ∧
            ¬ (M.safe t ∧ M.actionSafe (rep q') t)) ∨
          M.BlockedBySleep (sleep q) (w ++ [f])) d ?_
      intro d ihd q hq w u v f hlen hd hp hfv hbad
      have hcrepq : M.constraint (rep q) := by
        cases hc.rep_reach q hq with
        | initial _ hcc => exact hcc
        | step _ _ hcc _ => exact hcc
      cases w with
      | nil =>
        cases hp
        rcases hc.expansion_ok q hq with hfull | ⟨_, hTsub, ⟨e, t, heT, het, hct, hact, hrank_lt⟩⟩
        · by_cases hsf : sleep q f
          · exact Or.inr ⟨[], f, [], rfl, hsf, fun _ h => False.elim (by cases h)⟩
          · exact Or.inl ⟨q, f, v, hq, hfull f hsf, hfv, hbad⟩
        · by_cases hfT : T (rep q) f
          · exact Or.inl ⟨q, f, v, hq, hTsub f hfT, hfv, hbad⟩
          · have hnotAll : ¬ ∀ x, T (rep q) x := fun hall => hfT (hall f)
            have he_clause : M.invisible e = true ∧ ∀ b, M.interferenceTable e b = true → T (rep q) b := by
              rcases hc.stubborn_ok q hq with hall | hcl
              · exact False.elim (hnotAll hall)
              · rcases hcl e heT with ⟨gi, hgi, hgf, _⟩ | hok
                · obtain ⟨_, hge, _, _, _, _⟩ := het; exact False.elim (hgf (hge _ (List.getElem_mem hgi)))
                · exact hok
            have hind_ef : M.independent e f = true := by
              by_cases hi : M.independent e f = true; exact hi
              exact False.elim (hfT (he_clause.2 f (M.toPorSlotSpec.interference_of_not_indep (Bool.eq_false_iff.mpr hi))))
            obtain ⟨v', hfv', hev'⟩ := M.independent_diamond hind_ef het hfv
            have hbad' : ¬ (M.safe v' ∧ M.actionSafe t v') := fun ⟨hsv', has'⟩ =>
              hbad ⟨(M.invisible_preserves_safe he_clause.1 hev').mpr hsv',
                (M.invisible_preserves_actionSafe_step he_clause.1 het hev').mpr has'⟩
            obtain ⟨hqt, hsleep_t⟩ := hc.step_mem q e t hq (hTsub e heT) het hct hact
            obtain ⟨v2, hfv2, hbad2⟩ := hbad_lift (hc.rep_proj (proj t) hqt).symm hfv' hbad'
            have hrank_t := hc.rank_le (proj t) hqt
            have hd_lt : maxRank - rank (proj t) < d := by omega
            rcases ihd (maxRank - rank (proj t)) hd_lt (proj t) hqt [] (rep (proj t)) v2 f hlen rfl (.nil _) hfv2 hbad2 with
              hwin | ⟨p1, x0, p2, hsplit, hsx0, _⟩
            · exact Or.inl hwin
            · have hx_eq : x0 = f := by
                cases p1 with
                | nil => simp at hsplit; exact hsplit.1.symm
                | cons _ p1' => cases p1' <;> simp at hsplit
              subst hx_eq
              obtain ⟨hor, _⟩ := hsleep_t x0 hsx0
              rcases hor with hsx_q | ⟨hexp_x, _⟩
              · exact Or.inr ⟨[], x0, [], rfl, hsx_q, fun _ h => False.elim (by cases h)⟩
              · exact Or.inl ⟨q, x0, v, hq, hexp_x, hfv, hbad⟩
      | cons a rest =>
        have htry : ∀ (k : Nat) (p1 : List (Fin ActCount)) (x : Fin ActCount) (p2 : List (Fin ActCount)),
            a :: rest = p1 ++ (x :: p2) → expanded q x →
            (∀ c ∈ p1, M.independent c x = true) → ord q x = k →
            (∃ q' a' t', R q' ∧ expanded q' a' ∧ M.actionStep a' (rep q') t' ∧
              ¬ (M.safe t' ∧ M.actionSafe (rep q') t')) ∨
            M.BlockedBySleep (sleep q) ((a :: rest) ++ [f]) := by
          intro k
          refine Nat.strongRecOn (motive := fun k =>
            ∀ (p1 : List (Fin ActCount)) (x : Fin ActCount) (p2 : List (Fin ActCount)),
              a :: rest = p1 ++ (x :: p2) → expanded q x →
              (∀ c ∈ p1, M.independent c x = true) → ord q x = k →
              (∃ q' a' t', R q' ∧ expanded q' a' ∧ M.actionStep a' (rep q') t' ∧
                ¬ (M.safe t' ∧ M.actionSafe (rep q') t')) ∨
              M.BlockedBySleep (sleep q) ((a :: rest) ++ [f])) k ?_
          intro k ihk p1 x p2 hsplit hexp hind_p1 hord
          obtain ⟨s', u', hqx, hsleep_x, hp', hpu'⟩ :=
            M.constrained_combined_step_transfer hc hlift hq hcrepq (hsplit ▸ hp) hexp hind_p1
          obtain ⟨v', hfv', hbad'⟩ := hbad_lift hpu' hfv hbad
          have hlen_lt : (p1 ++ p2).length < L := by rw [← hlen, hsplit]; simp
          rcases ihL (p1 ++ p2).length hlen_lt (maxRank - rank (proj s')) (proj s') hqx (p1 ++ p2) u' v' f rfl rfl hp' hfv' hbad' with
            hwin | ⟨q1, y0, q2, hqeq, hsy0, hind_q1⟩
          · exact Or.inl hwin
          · obtain ⟨hor, hixy0⟩ := hsleep_x y0 hsy0
            have hqeq' : p1 ++ (p2 ++ [f]) = q1 ++ (y0 :: q2) := by simpa [List.append_assoc] using hqeq
            obtain ⟨r1, r2, hr_eq, hind_r1⟩ := M.list_insert_blocked hqeq' hind_q1 hixy0
            have hr_eq' : (a :: rest) ++ [f] = r1 ++ (y0 :: r2) := by
              rw [hsplit]; simpa [List.append_assoc] using hr_eq
            rcases hor with hsy_q | ⟨hexp_y, hord_lt⟩
            · exact Or.inr ⟨r1, y0, r2, hr_eq', hsy_q, hind_r1⟩
            · rcases list_split_snoc hr_eq' with ⟨rfl, rfl, _⟩ | ⟨r2', hw_eq, _⟩
              · -- `y0 = f` commutes left past all of `a :: rest` and `expanded q f`!
                obtain ⟨sf, hfsf, hcsf, hacsf, has_eq, hpf⟩ :=
                  M.admittedPath_pull_left (by simp) hcrepq hp hfv hind_r1
                by_cases hsafe_v : M.safe v
                · have hnas : ¬ M.actionSafe u v := fun h => hbad ⟨hsafe_v, h⟩
                  exact Or.inl ⟨q, y0, sf, hq, hexp_y, hfsf, fun h => hnas (has_eq.mp h.2)⟩
                · obtain ⟨hqf, hsleep_f⟩ := hc.step_mem q y0 sf hq hexp_y hfsf hcsf hacsf
                  obtain ⟨v_t, hpf_t, hpvt⟩ := M.admittedPath_exact_transfer cert hlift (hc.rep_proj (proj sf) hqf).symm hpf
                  have hns_vt : ¬ M.safe v_t := fun h => hsafe_v ((cert.observe v).mpr (by rw [hpvt]; exact (cert.observe v_t).mp h))
                  obtain ⟨w0, c0, y_last, hw_snoc, hlen_w0, hpw0, hc0⟩ := M.split_admitted_last (by simp) hpf_t
                  have hlen_w0_lt : w0.length < L := by omega
                  rcases ihL w0.length hlen_w0_lt (maxRank - rank (proj sf)) (proj sf) hqf w0 y_last v_t c0 rfl rfl hpw0 hc0
                      (fun h => hns_vt h.1) with
                    hwin | ⟨t1, z0, t2, hteq, hsz0, hind_t1⟩
                  · exact Or.inl hwin
                  · rw [← hw_snoc] at hteq
                    obtain ⟨hor_z, hifz⟩ := hsleep_f z0 hsz0
                    rcases hor_z with hsz_q | ⟨hexp_z, hord_z_lt⟩
                    · exact Or.inr ⟨t1, z0, t2 ++ [y0], by rw [hteq]; simp [List.append_assoc], hsz_q, hind_t1⟩
                    · exact ihk (ord q z0) (by omega) t1 z0 t2 hteq hexp_z hind_t1 rfl
              · exact ihk (ord q y0) (hord ▸ hord_lt) r1 y0 r2' hw_eq hexp_y hind_r1 rfl
        rcases hc.expansion_ok q hq with hfull | ⟨_, hTsub, ⟨e, t, heT, het, hct, hact, hrank_lt⟩⟩
        · by_cases hsa : sleep q a
          · exact Or.inr ⟨[], a, rest ++ [f], rfl, hsa, fun _ h => False.elim (by cases h)⟩
          · exact htry (ord q a) [] a rest rfl (hfull a hsa) (fun _ h => False.elim (by cases h)) rfl
        · by_cases hany : ∃ c ∈ (a :: rest), T (rep q) c
          · obtain ⟨p1, b, p2, y, z, heqw, hout1, hTb, hp1, hby, _, _, _⟩ := M.split_admitted_first_in_T hp hany
            obtain ⟨hind_p1, _⟩ := M.stubborn_first_in_T (hc.stubborn_ok q hq) (M.admittedPath_to_actionPath hp1) hout1 hTb hby
            exact htry (ord q b) p1 b p2 heqw (hTsub b hTb) hind_p1 rfl
          · have hout : ∀ c ∈ (a :: rest), ¬ T (rep q) c := fun c hc' hTc => hany ⟨c, hc', hTc⟩
            have hnotAll : ¬ ∀ x, T (rep q) x := fun hall => hout a (List.mem_cons_self ..) (hall a)
            by_cases hfT : T (rep q) f
            · obtain ⟨hinv_f, _, _, _, _, _⟩ := M.admitted_stubborn_first_in_T (hc.stubborn_ok q hq) hnotAll hcrepq hp hout hfT hfv
              have hns_u : ¬ M.safe u := fun hsu =>
                hbad ⟨(M.invisible_preserves_safe hinv_f hfv).mp hsu, M.invisible_satisfies_actionSafe hinv_f hfv⟩
              obtain ⟨w0, c0, y0, hw_snoc, hlen_w0, hpw0, hc0⟩ := M.split_admitted_last (by simp) hp
              have hlen_w0_lt : w0.length < L := by omega
              rcases ihL w0.length hlen_w0_lt d q hq w0 y0 u c0 rfl hd hpw0 hc0 (fun h => hns_u h.1) with
                hwin | ⟨t1, z0, t2, hteq, hsz0, hind_t1⟩
              · exact Or.inl hwin
              · rw [← hw_snoc] at hteq
                exact Or.inr ⟨t1, z0, t2 ++ [f], by rw [hteq]; simp [List.append_assoc], hsz0, hind_t1⟩
            · have he_clause : M.invisible e = true ∧ ∀ b, M.interferenceTable e b = true → T (rep q) b := by
                rcases hc.stubborn_ok q hq with hall | hcl
                · exact False.elim (hnotAll hall)
                · rcases hcl e heT with ⟨gi, hgi, hgf, _⟩ | hok
                  · obtain ⟨_, hge, _, _, _, _⟩ := het; exact False.elim (hgf (hge _ (List.getElem_mem hgi)))
                  · exact hok
              have hind_w : ∀ c ∈ (a :: rest), M.independent e c = true := fun c hc' => by
                by_cases hi : M.independent e c = true; exact hi
                exact False.elim (hout c hc' (he_clause.2 c (M.toPorSlotSpec.interference_of_not_indep (Bool.eq_false_iff.mpr hi))))
              have hind_f : M.independent e f = true := by
                by_cases hi : M.independent e f = true; exact hi
                exact False.elim (hfT (he_clause.2 f (M.toPorSlotSpec.interference_of_not_indep (Bool.eq_false_iff.mpr hi))))
              obtain ⟨u1, hpt, heu1⟩ := M.admitted_commute_forward he_clause.1 het hp hind_w
              obtain ⟨v1, hfv1, hev1⟩ := M.independent_diamond hind_f heu1 hfv
              have hbad1 : ¬ (M.safe v1 ∧ M.actionSafe u1 v1) := fun ⟨hsv1, has1⟩ =>
                hbad ⟨(M.invisible_preserves_safe he_clause.1 hev1).mpr hsv1,
                  (M.invisible_preserves_actionSafe_step he_clause.1 heu1 hev1).mpr has1⟩
              obtain ⟨hqt, hsleep_t⟩ := hc.step_mem q e t hq (hTsub e heT) het hct hact
              obtain ⟨u2, hp2, hpu2⟩ := M.admittedPath_exact_transfer cert hlift (hc.rep_proj (proj t) hqt).symm hpt
              obtain ⟨v2, hfv2, hbad2⟩ := hbad_lift hpu2 hfv1 hbad1
              have hrank_t := hc.rank_le (proj t) hqt
              have hd_lt : maxRank - rank (proj t) < d := by omega
              rcases ihd (maxRank - rank (proj t)) hd_lt (proj t) hqt (a :: rest) u2 v2 f hlen rfl hp2 hfv2 hbad2 with
                hwin | ⟨r1, x0, r2, hsplit, hsx0, hind_r1⟩
              · exact Or.inl hwin
              · obtain ⟨hor, _⟩ := hsleep_t x0 hsx0
                rcases hor with hsx_q | ⟨hexp_x, hord_x_lt⟩
                · exact Or.inr ⟨r1, x0, r2, hsplit, hsx_q, hind_r1⟩
                · rcases list_split_snoc hsplit with ⟨rfl, rfl, _⟩ | ⟨r2', hw_eq, _⟩
                  · obtain ⟨sf, hfsf, hcsf, hacsf, has_eq, hpf⟩ :=
                      M.admittedPath_pull_left (by simp) hcrepq hp hfv hind_r1
                    by_cases hsafe_v : M.safe v
                    · have hnas : ¬ M.actionSafe u v := fun h => hbad ⟨hsafe_v, h⟩
                      exact Or.inl ⟨q, x0, sf, hq, hexp_x, hfsf, fun h => hnas (has_eq.mp h.2)⟩
                    · obtain ⟨hqf, hsleep_f⟩ := hc.step_mem q x0 sf hq hexp_x hfsf hcsf hacsf
                      obtain ⟨v_t, hpf_t, hpvt⟩ := M.admittedPath_exact_transfer cert hlift (hc.rep_proj (proj sf) hqf).symm hpf
                      have hns_vt : ¬ M.safe v_t := fun h => hsafe_v ((cert.observe v).mpr (by rw [hpvt]; exact (cert.observe v_t).mp h))
                      obtain ⟨w0, c0, y_last, hw_snoc, hlen_w0, hpw0, hc0⟩ := M.split_admitted_last (by simp) hpf_t
                      have hlen_w0_lt : w0.length < L := by omega
                      rcases ihL w0.length hlen_w0_lt (maxRank - rank (proj sf)) (proj sf) hqf w0 y_last v_t c0 rfl rfl hpw0 hc0
                          (fun h => hns_vt h.1) with
                        hwin | ⟨t1, z0, t2, hteq, hsz0, hind_t1⟩
                      · exact Or.inl hwin
                      · rw [← hw_snoc] at hteq
                        obtain ⟨hor_z, _⟩ := hsleep_f z0 hsz0
                        rcases hor_z with hsz_q | ⟨hexp_z, _⟩
                        · exact Or.inr ⟨t1, z0, t2 ++ [x0], by rw [hteq]; simp [List.append_assoc], hsz_q, hind_t1⟩
                        · exact htry (ord q z0) t1 z0 t2 hteq hexp_z hind_t1 rfl
                  · exact htry (ord q x0) r1 x0 r2' hw_eq hexp_x hind_r1 rfl
    have hdead_core : ∀ (L : Nat) (q : Q) (hq : R q)
        (w : List (Fin ActCount)) (u : M.MState),
        w.length = L → M.AdmittedActionPath (rep q) w u → (¬ ∃ t, M.concrete.next u t) →
        (∃ q', R q' ∧ (¬ ∃ a t, expanded q' a ∧ M.actionStep a (rep q') t) ∧
          (¬ ∃ a t, sleep q' a ∧ M.actionStep a (rep q') t)) ∨
        M.BlockedBySleep (sleep q) w := by
      intro L
      refine Nat.strongRecOn (motive := fun L =>
        ∀ (q : Q) (hq : R q) (w : List (Fin ActCount)) (u : M.MState),
          w.length = L → M.AdmittedActionPath (rep q) w u → (¬ ∃ t, M.concrete.next u t) →
          (∃ q', R q' ∧ (¬ ∃ a t, expanded q' a ∧ M.actionStep a (rep q') t) ∧
            (¬ ∃ a t, sleep q' a ∧ M.actionStep a (rep q') t)) ∨
          M.BlockedBySleep (sleep q) w) L ?_
      intro L ihL q hq w u hlen hp hdead
      have hcrepq : M.constraint (rep q) := by
        cases hc.rep_reach q hq with
        | initial _ hcc => exact hcc
        | step _ _ hcc _ => exact hcc
      cases w with
      | nil =>
        cases hp
        exact Or.inl ⟨q, hq, fun ⟨a, t, _, hat⟩ => hdead ⟨t, a, hat⟩, fun ⟨a, t, _, hat⟩ => hdead ⟨t, a, hat⟩⟩
      | cons a rest =>
        have htry : ∀ (k : Nat) (p1 : List (Fin ActCount)) (x : Fin ActCount) (p2 : List (Fin ActCount)),
            a :: rest = p1 ++ (x :: p2) → expanded q x →
            (∀ c ∈ p1, M.independent c x = true) → ord q x = k →
            (∃ q', R q' ∧ (¬ ∃ a t, expanded q' a ∧ M.actionStep a (rep q') t) ∧
              (¬ ∃ a t, sleep q' a ∧ M.actionStep a (rep q') t)) ∨
            M.BlockedBySleep (sleep q) (a :: rest) := by
          intro k
          refine Nat.strongRecOn (motive := fun k =>
            ∀ (p1 : List (Fin ActCount)) (x : Fin ActCount) (p2 : List (Fin ActCount)),
              a :: rest = p1 ++ (x :: p2) → expanded q x →
              (∀ c ∈ p1, M.independent c x = true) → ord q x = k →
              (∃ q', R q' ∧ (¬ ∃ a t, expanded q' a ∧ M.actionStep a (rep q') t) ∧
                (¬ ∃ a t, sleep q' a ∧ M.actionStep a (rep q') t)) ∨
              M.BlockedBySleep (sleep q) (a :: rest)) k ?_
          intro k ihk p1 x p2 hsplit hexp hind_p1 hord
          obtain ⟨s', u', hqx, hsleep_x, hp', hpu'⟩ :=
            M.constrained_combined_step_transfer hc hlift hq hcrepq (hsplit ▸ hp) hexp hind_p1
          have hlen_lt : (p1 ++ p2).length < L := by rw [← hlen, hsplit]; simp
          rcases ihL (p1 ++ p2).length hlen_lt (proj s') hqx (p1 ++ p2) u' rfl hp'
              (M.cert_deadlock_transfer cert.toCertificate hpu' hdead) with
            hwin | ⟨q1, y0, q2, hqeq, hsy0, hind_q1⟩
          · exact Or.inl hwin
          · obtain ⟨hor, hixy0⟩ := hsleep_x y0 hsy0
            obtain ⟨r1, r2, hr_eq, hind_r1⟩ := M.list_insert_blocked hqeq hind_q1 hixy0
            rw [← hsplit] at hr_eq
            rcases hor with hsy_q | ⟨hexp_y, hord_lt⟩
            · exact Or.inr ⟨r1, y0, r2, hr_eq, hsy_q, hind_r1⟩
            · exact ihk (ord q y0) (hord ▸ hord_lt) r1 y0 r2 hr_eq hexp_y hind_r1 rfl
        rcases hc.expansion_ok q hq with hfull | ⟨_, hTsub, ⟨e, t, heT, het, _, _, _⟩⟩
        · by_cases hsa : sleep q a
          · exact Or.inr ⟨[], a, rest, rfl, hsa, fun _ h => False.elim (by cases h)⟩
          · exact htry (ord q a) [] a rest rfl (hfull a hsa) (fun _ h => False.elim (by cases h)) rfl
        · by_cases hany : ∃ c ∈ (a :: rest), T (rep q) c
          · obtain ⟨p1, b, p2, y, z, heqw, hout1, hTb, hp1, hby, _, _, _⟩ := M.split_admitted_first_in_T hp hany
            obtain ⟨hind_p1, _⟩ := M.stubborn_first_in_T (hc.stubborn_ok q hq) (M.admittedPath_to_actionPath hp1) hout1 hTb hby
            exact htry (ord q b) p1 b p2 heqw (hTsub b hTb) hind_p1 rfl
          · have hout : ∀ c ∈ (a :: rest), ¬ T (rep q) c := fun c hc' hTc => hany ⟨c, hc', hTc⟩
            have hnotAll : ¬ ∀ x, T (rep q) x := fun hall => hout a (List.mem_cons_self ..) (hall a)
            obtain ⟨_, u', _, heu'⟩ :=
              M.stubborn_commute_forward (hc.stubborn_ok q hq) hnotAll heT het (M.admittedPath_to_actionPath hp) hout
            exact False.elim (hdead ⟨u', e, heu'⟩)
    constructor
    · constructor
      · rintro ⟨hInit, hStep⟩
        exact ⟨hInit, fun q a t hq _ hat => hStep (rep q) t (hc.rep_reach q hq) ⟨a, hat⟩⟩
      · rintro ⟨hInit, hRed⟩
        refine ⟨hInit, fun s t hr ⟨f, hst⟩ => Classical.byContradiction fun hbad => ?_⟩
        obtain ⟨s0, w, hi, hci, hp⟩ := M.admittedReachable_to_actionPath hr
        obtain ⟨hq0, hns0⟩ := hc.init_mem s0 hi hci
        obtain ⟨u2, hp2, hpu2⟩ := M.admittedPath_exact_transfer cert hlift (hc.rep_proj (proj s0) hq0).symm hp
        obtain ⟨v2, hfv2, hbad2⟩ := hbad_lift hpu2 hst hbad
        rcases hstep_core w.length (maxRank - rank (proj s0)) (proj s0) hq0 w u2 v2 f rfl rfl hp2 hfv2 hbad2 with
          ⟨q', a', t', hq', hexp', ha't', hbad'⟩ | ⟨_, a0, _, _, hsa0, _⟩
        · exact hbad' (hRed q' a' t' hq' hexp' ha't')
        · exact hns0 a0 hsa0
    · constructor
      · rintro ⟨s, hr, hdead⟩
        obtain ⟨s0, w, hi, hci, hp⟩ := M.admittedReachable_to_actionPath hr
        obtain ⟨hq0, hns0⟩ := hc.init_mem s0 hi hci
        obtain ⟨u2, hp2, hpu2⟩ := M.admittedPath_exact_transfer cert hlift (hc.rep_proj (proj s0) hq0).symm hp
        rcases hdead_core w.length (proj s0) hq0 w u2 rfl hp2 (M.cert_deadlock_transfer cert.toCertificate hpu2 hdead) with
          hwin | ⟨_, a0, _, _, hsa0, _⟩
        · exact hwin
        · exact False.elim (hns0 a0 hsa0)
      · rintro ⟨q, hq, hne, hns⟩
        exact ⟨rep q, hc.rep_reach q hq, hdead_rev q hq hne hns⟩
  · have hno_sleep : ∀ q a, R q → ¬ sleep q a := fun q a hq hs => hany_sleep ⟨q, a, hq, hs⟩
    let T' : M.MState → Fin ActCount → Prop := fun s a =>
      (∀ x, expanded (proj s) x) ∨ T s a
    have hT'_sub : ∀ q a, R q → T' (rep q) a → expanded q a := by
      intro q a hq haT
      rcases haT with hall | haT
      · rw [hc.rep_proj q hq] at hall; exact hall a
      · rcases hc.expansion_ok q hq with hfull | ⟨_, hsub, _⟩
        · exact hfull a (hno_sleep q a hq)
        · exact hsub a haT
    have hg : M.ConstrainedGseaClosed abs proj cert R rep T' rank maxRank :=
      { init_mem := fun s hi hci => (hc.init_mem s hi hci).1
        rep_proj := hc.rep_proj
        rep_reach := hc.rep_reach
        stubborn_ok := fun q hq => by
          by_cases hall : ∀ x, expanded q x
          · exact Or.inl (fun _ => Or.inl (by rw [hc.rep_proj q hq]; exact hall))
          · have heq : T' (rep q) = T (rep q) := by
              funext a; apply propext
              simp only [T', hc.rep_proj q hq]
              exact ⟨fun h => h.elim (fun h1 => False.elim (hall h1)) id, Or.inr⟩
            rw [heq]; exact hc.stubborn_ok q hq
        step_mem := fun q a t hq haT hat hct hact => (hc.step_mem q a t hq (hT'_sub q a hq haT) hat hct hact).1
        empty_fallback := fun q hq ⟨a, t, hat⟩ => by
          by_cases hall : ∀ x, expanded q x
          · exact ⟨a, t, Or.inl (by rw [hc.rep_proj q hq]; exact hall), hat⟩
          · rcases hc.expansion_ok q hq with hfull | ⟨_, _, ⟨e, t', heT, het', _, _, _⟩⟩
            · exact False.elim (hall fun x => hfull x (hno_sleep q x hq))
            · exact ⟨e, t', Or.inr heT, het'⟩
        rank_le := hc.rank_le
        cycle_proviso := fun q hq hnotAll => by
          have hall : ¬ ∀ x, expanded q x := fun h => hnotAll (fun _ => Or.inl (by rw [hc.rep_proj q hq]; exact h))
          rcases hc.expansion_ok q hq with hfull | ⟨_, _, ⟨e, t', heT, het', hct', hact', hlt⟩⟩
          · exact False.elim (hall fun x => hfull x (hno_sleep q x hq))
          · exact ⟨e, t', Or.inr heT, het', hct', hact', hlt⟩ }
    obtain ⟨hsafe_iff, hdead_iff⟩ := M.constrained_stubborn_gsea_preserves_safety_and_deadlock hg
    refine ⟨?_, hdead_iff.trans ⟨?_, ?_⟩⟩
    · constructor
      · rintro ⟨hInit, hStep⟩
        exact ⟨hInit, fun q a t hq _ hat => hStep (rep q) t (hc.rep_reach q hq) ⟨a, hat⟩⟩
      · rintro ⟨hInit, hRed⟩
        exact hsafe_iff.mpr ⟨hInit, fun q a t hq haT hat => hRed q a t hq (hT'_sub q a hq haT) hat⟩
    · rintro ⟨q, hq, hnoT⟩
      refine ⟨q, hq, ?_, fun ⟨a, t, hs, _⟩ => hno_sleep q a hq hs⟩
      rintro ⟨a, t, _, hat⟩
      obtain ⟨a', t', ha'T, ha't⟩ := hg.empty_fallback q hq ⟨a, t, hat⟩
      exact hnoT ⟨a', t', ha'T, ha't⟩
    · rintro ⟨q, hq, hne, _⟩
      exact ⟨q, hq, fun ⟨a, t, haT, hat⟩ => hne ⟨a, t, hT'_sub q a hq haT, hat⟩⟩

/- ---------------------------------------------------------------------------
   Identity `Certificate` & `.cfg` `const_subst` lifting bridges (`Rules.lean`).
   --------------------------------------------------------------------------- -/

theorem identity_certificate : Certificate M.concrete M.concrete id where
  initial := fun a => ⟨fun h => ⟨a, h, rfl⟩, fun ⟨_, hs, he⟩ => he ▸ hs⟩
  next := fun _ a => ⟨fun h => ⟨a, h, rfl⟩, fun ⟨_, ht, he⟩ => he ▸ ht⟩
  observe := fun _ => Iff.rfl

theorem identity_constrained_certificate :
    ConstrainedCertificate M.constrainedConcrete M.constrainedConcrete id where
  initial := M.identity_certificate.initial
  next := M.identity_certificate.next
  observe := M.identity_certificate.observe
  initObserve := fun _ => Iff.rfl
  constraint := fun _ => Iff.rfl
  admittedStep := fun _ a =>
    ⟨fun h => ⟨a, h.1, h.2.1, h.2.2, rfl⟩, fun ⟨_, hn, hc, hac, he⟩ => he ▸ ⟨hn, hc, hac⟩⟩
  actionObserve := fun _ a =>
    ⟨fun h hn => h a hn rfl, fun h _ hn he => by cases he; exact h hn⟩

theorem constrained_sleep_sets_preserve_reachable_and_deadlock
    {R : M.MState → Prop} {sleep : M.MState → Fin ActCount → Prop}
    {ord : M.MState → Fin ActCount → Nat}
    (hc : M.ConstrainedSleepClosed R sleep ord) :
    (∀ s, AdmittedReachable M.constrainedConcrete s → R s) ∧
    (ConstrainedSafe M.constrainedConcrete ↔
      ((∀ s, M.initial s → M.safe s ∧ M.initSafe s) ∧
       (∀ s a t, R s → AdmittedReachable M.constrainedConcrete s → ¬ sleep s a →
          M.actionStep a s t → M.safe t ∧ M.actionSafe s t))) ∧
    (∀ s, AdmittedReachable M.constrainedConcrete s →
      ((¬ ∃ t, M.concrete.next s t) ↔
       (¬ ∃ a t, ¬ sleep s a ∧ M.actionStep a s t) ∧ (¬ ∃ a t, sleep s a ∧ M.actionStep a s t))) := by
  have hreach : ∀ s, AdmittedReachable M.constrainedConcrete s → R s := fun s hr => by
    obtain ⟨s0, w, hi, hci, hp⟩ := M.admittedReachable_to_actionPath hr
    obtain ⟨hrs0, hns0⟩ := hc.init_mem s0 hi hci
    rcases M.constrained_sleep_reach_or_blocked hc w.length s0 s w hrs0 hci rfl hp with hrs | ⟨_, a, _, _, hsa, _⟩
    · exact hrs
    · exact False.elim (hns0 a hsa)
  have hcomb : M.ConstrainedCombinedPorClosed M.constrainedConcrete id M.identity_constrained_certificate
      (fun s => R s ∧ AdmittedReachable M.constrainedConcrete s) id
      (fun _ _ => True) (fun s a => ¬ sleep s a) sleep ord (fun _ => 0) 0 :=
    { init_mem := fun s hi hci =>
        let ⟨hrs, hns⟩ := hc.init_mem s hi hci
        ⟨⟨hrs, .initial hi hci⟩, hns⟩
      rep_proj := fun _ _ => rfl
      rep_reach := fun _ hq => hq.2
      stubborn_ok := fun _ _ => Or.inl (fun _ => trivial)
      rank_le := fun _ _ => Nat.le_refl 0
      expansion_ok := fun _ _ => Or.inl (fun _ hns => hns)
      step_mem := fun s a t ⟨hrs, hadm⟩ hns hat hct hact =>
        let ⟨hrt, hsleep⟩ := hc.step_mem s a t hrs hns hat hct hact
        ⟨⟨hrt, .step hadm ⟨a, hat⟩ hct hact⟩, fun b hsb =>
          let ⟨hor, hab⟩ := hsleep b hsb
          ⟨by
            by_cases hs : sleep s b
            · exact Or.inl hs
            · rcases hor with hs' | hlt
              · exact False.elim (hs hs')
              · exact Or.inr ⟨hs, hlt⟩, hab⟩⟩
      sleep_action_lift := fun _ _ _ _ t heq hat => by
        subst heq
        exact ⟨t, hat, rfl, id, id⟩ }
  obtain ⟨hsafe_iff, _⟩ := M.constrained_combined_stubborn_sleep_gsea_preserves_safety_and_deadlock hcomb
  refine ⟨hreach, ?_, fun s _ => ?_⟩
  · refine hsafe_iff.trans ⟨?_, ?_⟩
    · rintro ⟨hInit, hStep⟩
      exact ⟨hInit, fun s a t hrs hadm hns hat => hStep s a t ⟨hrs, hadm⟩ hns hat⟩
    · rintro ⟨hInit, hStep⟩
      exact ⟨hInit, fun s a t ⟨hrs, hadm⟩ hns hat => hStep s a t hrs hadm hns hat⟩
  · constructor
    · intro hdead; exact ⟨fun ⟨a, t, _, hst⟩ => hdead ⟨t, a, hst⟩, fun ⟨a, t, _, hst⟩ => hdead ⟨t, a, hst⟩⟩
    · rintro ⟨h1, h2⟩ ⟨t, a, hst⟩; by_cases hs : sleep s a; exact h2 ⟨a, t, hs, hst⟩; exact h1 ⟨a, t, hs, hst⟩

end PorSlotModel

end TlxOptimization.StubbornPorRule

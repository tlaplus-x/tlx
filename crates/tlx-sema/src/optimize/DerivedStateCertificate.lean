/- Inductively determined derived-state projection over `PipelineRule.Application`
   (`PipelineCertificate.lean`) and `Rules.lean`.

   Models scalar/whole-variable/record-field derived slots (`Fin SCount → V`)
   and keyed derived map slots (`Fin MCount → K → V`) proved equal to pure
   deterministic total functions `derive c` of retained core state `c : Core`.
   Per-branch update kinds (`ScalarUpdate`, `MapUpdate`) and core read/write
   dependency tables are kernel-checked (`by decide`) without assuming inductive
   preservation as a certificate premise. Because `valid s → reconstruct (project s) = s`,
   `project` is an exact bijection on `Reachable` states and composes directly
   with downstream `Certificate` / `ConstrainedCertificate` stages via
   `TlxOptimization.compose` and `TlxOptimization.composeConstrained`. -/
set_option autoImplicit false
namespace TlxOptimization.DerivedStateRule
open TlxOptimization PipelineRule
noncomputable section

inductive ScalarUpdate where
  | recompute
  | frame
  | stale
  deriving DecidableEq, Repr

inductive MapUpdate where
  | recomputeAll
  | frameAll
  | pointUpdate
  | stale
  deriving DecidableEq, Repr

def allFin (n : Nat) (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

theorem allFin_eq_true {n : Nat} {p : Fin n → Bool} (h : allFin n p = true) (i : Fin n) :
    p i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

def scalarStepOk {CoreCount KMapCount SCount StepCount : Nat}
    (scalarDeps : Fin SCount → Fin CoreCount → Bool)
    (scalarKMapDeps : Fin SCount → Fin KMapCount → Bool)
    (coreWrites : Fin StepCount → Fin CoreCount → Bool)
    (kmapWritesActor : Fin StepCount → Fin KMapCount → Bool)
    (kmapWritesGlobal : Fin StepCount → Fin KMapCount → Bool)
    (stepScalarUpd : Fin StepCount → Fin SCount → ScalarUpdate)
    (sb : Fin StepCount) (i : Fin SCount) : Bool :=
  match stepScalarUpd sb i with
  | .recompute => true
  | .frame =>
      allFin CoreCount (fun c => !scalarDeps i c || !coreWrites sb c) &&
      allFin KMapCount (fun m => !scalarKMapDeps i m || (!kmapWritesActor sb m && !kmapWritesGlobal sb m))
  | .stale => false

def mapStepOk {CoreCount KMapCount MCount StepCount : Nat}
    (mapScalarDeps : Fin MCount → Fin CoreCount → Bool)
    (mapKeyedDeps : Fin MCount → Fin KMapCount → Bool)
    (mapGlobalKMapDeps : Fin MCount → Fin KMapCount → Bool)
    (coreWrites : Fin StepCount → Fin CoreCount → Bool)
    (kmapWritesActor : Fin StepCount → Fin KMapCount → Bool)
    (kmapWritesGlobal : Fin StepCount → Fin KMapCount → Bool)
    (stepMapUpd : Fin StepCount → Fin MCount → MapUpdate)
    (sb : Fin StepCount) (j : Fin MCount) : Bool :=
  match stepMapUpd sb j with
  | .recomputeAll => true
  | .frameAll =>
      allFin CoreCount (fun c => !mapScalarDeps j c || !coreWrites sb c) &&
      allFin KMapCount (fun m => !(mapKeyedDeps j m || mapGlobalKMapDeps j m) || (!kmapWritesActor sb m && !kmapWritesGlobal sb m))
  | .pointUpdate =>
      allFin CoreCount (fun c => !mapScalarDeps j c || !coreWrites sb c) &&
      allFin KMapCount (fun m => !mapGlobalKMapDeps j m || (!kmapWritesActor sb m && !kmapWritesGlobal sb m)) &&
      allFin KMapCount (fun m => !mapKeyedDeps j m || !kmapWritesGlobal sb m)
  | .stale => false

structure DerivedSpec (CoreCount KMapCount SCount MCount InitCount StepCount : Nat) where
  scalarDeps : Fin SCount → Fin CoreCount → Bool
  scalarKMapDeps : Fin SCount → Fin KMapCount → Bool
  mapScalarDeps : Fin MCount → Fin CoreCount → Bool
  mapKeyedDeps : Fin MCount → Fin KMapCount → Bool
  mapGlobalKMapDeps : Fin MCount → Fin KMapCount → Bool
  initScalarOk : Fin InitCount → Fin SCount → Bool
  initMapOk : Fin InitCount → Fin MCount → Bool
  coreWrites : Fin StepCount → Fin CoreCount → Bool
  kmapWritesActor : Fin StepCount → Fin KMapCount → Bool
  kmapWritesGlobal : Fin StepCount → Fin KMapCount → Bool
  stepScalarUpd : Fin StepCount → Fin SCount → ScalarUpdate
  stepMapUpd : Fin StepCount → Fin MCount → MapUpdate
  nonEmpty : SCount > 0 ∨ MCount > 0
  initScalarPreserved : ∀ (ib : Fin InitCount) (i : Fin SCount), initScalarOk ib i = true
  initMapPreserved : ∀ (ib : Fin InitCount) (j : Fin MCount), initMapOk ib j = true
  stepScalarPreserved : ∀ (sb : Fin StepCount) (i : Fin SCount),
    scalarStepOk scalarDeps scalarKMapDeps coreWrites kmapWritesActor kmapWritesGlobal stepScalarUpd sb i = true
  stepMapPreserved : ∀ (sb : Fin StepCount) (j : Fin MCount),
    mapStepOk mapScalarDeps mapKeyedDeps mapGlobalKMapDeps coreWrites kmapWritesActor kmapWritesGlobal stepMapUpd sb j = true

abbrev DerivedVals (K V : Type) (SCount MCount : Nat) :=
  (Fin SCount → V) × (Fin MCount → K → V)

structure Model (CoreState K V W : Type)
    (CoreCount KMapCount SCount MCount InitCount StepCount : Nat)
    extends DerivedSpec CoreCount KMapCount SCount MCount InitCount StepCount where
  defaultVal : V
  readScalar : CoreState → Fin CoreCount → V
  readKMap : CoreState → Fin KMapCount → K → V
  evalScalar : Fin SCount → (Fin CoreCount → V) → (Fin KMapCount → K → V) → V
  evalMap : Fin MCount → (Fin CoreCount → V) → (Fin KMapCount → K → V) → K → V
  initGuard : Fin InitCount → CoreState → W → Prop
  stepGuard : Fin StepCount → CoreState → CoreState → W → Prop
  actor : Fin StepCount → W → K
  observe : CoreState → DerivedVals K V SCount MCount → Prop
  initObserve : CoreState → DerivedVals K V SCount MCount → Prop := fun _ _ => True
  constraint : CoreState → DerivedVals K V SCount MCount → Prop := fun _ _ => True
  actionConstraint : CoreState → CoreState → DerivedVals K V SCount MCount → DerivedVals K V SCount MCount → Prop :=
    fun _ _ _ _ => True
  actionObserve : CoreState → CoreState → DerivedVals K V SCount MCount → DerivedVals K V SCount MCount → Prop :=
    fun _ _ _ _ => True

namespace Model
variable {CoreState K V W : Type}
variable {CoreCount KMapCount SCount MCount InitCount StepCount : Nat}
variable (m : Model CoreState K V W CoreCount KMapCount SCount MCount InitCount StepCount)

abbrev DState (_m : Model CoreState K V W CoreCount KMapCount SCount MCount InitCount StepCount) :=
  CoreState × DerivedVals K V SCount MCount

def maskScalars (mask : Fin CoreCount → Bool) (c : CoreState) : Fin CoreCount → V :=
  fun idx => if mask idx then m.readScalar c idx else m.defaultVal

def maskKMapsAll (mask : Fin KMapCount → Bool) (c : CoreState) : Fin KMapCount → K → V :=
  fun idx k => if mask idx then m.readKMap c idx k else m.defaultVal

def maskKMapsForKey (keyedMask globalMask : Fin KMapCount → Bool) (c : CoreState) (k0 : K) :
    Fin KMapCount → K → V := by
  classical
  exact fun idx k =>
    if globalMask idx || (decide (k = k0) && keyedMask idx) then m.readKMap c idx k else m.defaultVal

def deriveScalar (i : Fin SCount) (c : CoreState) : V :=
  m.evalScalar i (m.maskScalars (m.scalarDeps i) c) (m.maskKMapsAll (m.scalarKMapDeps i) c)

def deriveMap (j : Fin MCount) (c : CoreState) (k : K) : V :=
  m.evalMap j (m.maskScalars (m.mapScalarDeps j) c)
    (m.maskKMapsForKey (m.mapKeyedDeps j) (m.mapGlobalKMapDeps j) c k) k

def derive (c : CoreState) : DerivedVals K V SCount MCount :=
  (fun i => m.deriveScalar i c, fun j k => m.deriveMap j c k)

def reconstruct (c : CoreState) : m.DState :=
  (c, m.derive c)

def project (s : m.DState) : CoreState := s.1

def valid (s : m.DState) : Prop := s.2 = m.derive s.1

theorem project_reconstruct (c : CoreState) : m.project (m.reconstruct c) = c := rfl

theorem reconstruct_project_of_valid {s : m.DState} (hv : m.valid s) :
    m.reconstruct (m.project s) = s :=
  Prod.ext rfl hv.symm

def coreFrame (sb : Fin StepCount) (a : K) (c d : CoreState) : Prop :=
  (∀ idx : Fin CoreCount, m.coreWrites sb idx = false → m.readScalar d idx = m.readScalar c idx) ∧
  (∀ idx : Fin KMapCount, ∀ k : K,
    m.kmapWritesGlobal sb idx = false → (k ≠ a ∨ m.kmapWritesActor sb idx = false) →
    m.readKMap d idx k = m.readKMap c idx k)

def scalarUpdateRel (sb : Fin StepCount) (i : Fin SCount) (_c d : CoreState) (pre post : V) : Prop :=
  match m.stepScalarUpd sb i with
  | .recompute => post = m.deriveScalar i d
  | .frame => post = pre
  | .stale => True

def mapUpdateRel (sb : Fin StepCount) (a : K) (j : Fin MCount) (_c d : CoreState) (pre post : K → V) : Prop :=
  match m.stepMapUpd sb j with
  | .recomputeAll => post = m.deriveMap j d
  | .frameAll => post = pre
  | .pointUpdate => post a = m.deriveMap j d a ∧ ∀ k : K, k ≠ a → post k = pre k
  | .stale => True

def concrete : System m.DState where
  initial s :=
    ∃ (ib : Fin InitCount) (w : W),
      m.initGuard ib s.1 w ∧
      (∀ i : Fin SCount, m.initScalarOk ib i = true → s.2.1 i = m.deriveScalar i s.1) ∧
      (∀ j : Fin MCount, m.initMapOk ib j = true → s.2.2 j = m.deriveMap j s.1)
  next s t :=
    ∃ (sb : Fin StepCount) (w : W),
      m.stepGuard sb s.1 t.1 w ∧
      m.coreFrame sb (m.actor sb w) s.1 t.1 ∧
      (∀ i : Fin SCount, m.scalarUpdateRel sb i s.1 t.1 (s.2.1 i) (t.2.1 i)) ∧
      (∀ j : Fin MCount, m.mapUpdateRel sb (m.actor sb w) j s.1 t.1 (s.2.2 j) (t.2.2 j))
  safe s := m.observe s.1 s.2

def reduced : System CoreState where
  initial c := ∃ (ib : Fin InitCount) (w : W), m.initGuard ib c w
  next c d := ∃ (sb : Fin StepCount) (w : W), m.stepGuard sb c d w ∧ m.coreFrame sb (m.actor sb w) c d
  safe c := m.observe c (m.derive c)

private theorem deriveScalar_preserved_by_frame (sb : Fin StepCount) (a : K) (i : Fin SCount)
    (c d : CoreState) (hf : m.coreFrame sb a c d)
    (hstep : m.stepScalarUpd sb i = .frame) :
    m.deriveScalar i d = m.deriveScalar i c := by
  have hok := m.stepScalarPreserved sb i
  unfold scalarStepOk at hok
  rw [hstep] at hok
  have ⟨hCore, hKMap⟩ := Bool.and_eq_true_iff.mp hok
  unfold deriveScalar
  have hs : m.maskScalars (m.scalarDeps i) d = m.maskScalars (m.scalarDeps i) c := by
    funext idx
    unfold maskScalars
    cases hdep : m.scalarDeps i idx with
    | false => rfl
    | true =>
      have h1 := allFin_eq_true hCore idx
      rw [hdep] at h1
      simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h1
      simp only [↓reduceIte, hf.1 idx h1]
  have hm : m.maskKMapsAll (m.scalarKMapDeps i) d = m.maskKMapsAll (m.scalarKMapDeps i) c := by
    funext idx k
    unfold maskKMapsAll
    cases hdep : m.scalarKMapDeps i idx with
    | false => rfl
    | true =>
      have h1 := allFin_eq_true hKMap idx
      rw [hdep] at h1
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h1
      simp only [↓reduceIte, hf.2 idx k h1.2 (Or.inr h1.1)]
  rw [hs, hm]

private theorem deriveMap_preserved_by_frameAll (sb : Fin StepCount) (a : K) (j : Fin MCount)
    (c d : CoreState) (hf : m.coreFrame sb a c d)
    (hstep : m.stepMapUpd sb j = .frameAll) :
    m.deriveMap j d = m.deriveMap j c := by
  have hok := m.stepMapPreserved sb j
  unfold mapStepOk at hok
  rw [hstep] at hok
  have ⟨hCore, hKMap⟩ := Bool.and_eq_true_iff.mp hok
  funext k0
  unfold deriveMap
  have hs : m.maskScalars (m.mapScalarDeps j) d = m.maskScalars (m.mapScalarDeps j) c := by
    funext idx
    unfold maskScalars
    cases hdep : m.mapScalarDeps j idx with
    | false => rfl
    | true =>
      have h1 := allFin_eq_true hCore idx
      rw [hdep] at h1
      simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h1
      simp only [↓reduceIte, hf.1 idx h1]
  have hm : m.maskKMapsForKey (m.mapKeyedDeps j) (m.mapGlobalKMapDeps j) d k0 =
      m.maskKMapsForKey (m.mapKeyedDeps j) (m.mapGlobalKMapDeps j) c k0 := by
    classical
    funext idx k
    unfold maskKMapsForKey
    by_cases huse : (m.mapGlobalKMapDeps j idx || (decide (k = k0) && m.mapKeyedDeps j idx)) = true
    · have hor : (m.mapKeyedDeps j idx || m.mapGlobalKMapDeps j idx) = true := by
        cases hglob : m.mapGlobalKMapDeps j idx <;> cases hkey : m.mapKeyedDeps j idx <;> simp_all
      have h1 := allFin_eq_true hKMap idx
      rw [hor] at h1
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h1
      simp only [huse, ↓reduceIte, hf.2 idx k h1.2 (Or.inr h1.1)]
    · simp only [huse, Bool.false_eq_true, ↓reduceIte]
  rw [hs, hm]

private theorem deriveMap_preserved_other_key (sb : Fin StepCount) (a : K) (j : Fin MCount)
    (c d : CoreState) (hf : m.coreFrame sb a c d)
    (hstep : m.stepMapUpd sb j = .pointUpdate) (k0 : K) (hne : k0 ≠ a) :
    m.deriveMap j d k0 = m.deriveMap j c k0 := by
  have hok := m.stepMapPreserved sb j
  unfold mapStepOk at hok
  rw [hstep] at hok
  have ⟨hCoreGlob, hKey⟩ := Bool.and_eq_true_iff.mp hok
  have ⟨hCore, hGlob⟩ := Bool.and_eq_true_iff.mp hCoreGlob
  unfold deriveMap
  have hs : m.maskScalars (m.mapScalarDeps j) d = m.maskScalars (m.mapScalarDeps j) c := by
    funext idx
    unfold maskScalars
    cases hdep : m.mapScalarDeps j idx with
    | false => rfl
    | true =>
      have h1 := allFin_eq_true hCore idx
      rw [hdep] at h1
      simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h1
      simp only [↓reduceIte, hf.1 idx h1]
  have hm : m.maskKMapsForKey (m.mapKeyedDeps j) (m.mapGlobalKMapDeps j) d k0 =
      m.maskKMapsForKey (m.mapKeyedDeps j) (m.mapGlobalKMapDeps j) c k0 := by
    classical
    funext idx k
    unfold maskKMapsForKey
    cases hglob : m.mapGlobalKMapDeps j idx with
    | true =>
      have h1 := allFin_eq_true hGlob idx
      rw [hglob] at h1
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h1
      simp only [Bool.true_or, ↓reduceIte, hf.2 idx k h1.2 (Or.inr h1.1)]
    | false =>
      simp only [Bool.false_or]
      by_cases hk : k = k0
      · subst hk
        cases hkd : m.mapKeyedDeps j idx with
        | false => simp
        | true =>
          have h1 := allFin_eq_true hKey idx
          rw [hkd] at h1
          simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h1
          simp only [decide_true, Bool.true_and, ↓reduceIte, hf.2 idx k h1 (Or.inl hne)]
      · simp [hk]
  rw [hs, hm]

theorem initial_valid (s : m.DState) (hi : m.concrete.initial s) : m.valid s := by
  obtain ⟨ib, _, _, hs, hm⟩ := hi
  apply Prod.ext
  · funext i; exact hs i (m.initScalarPreserved ib i)
  · funext j; exact hm j (m.initMapPreserved ib j)

theorem step_valid (s t : m.DState) (hv : m.valid s) (hn : m.concrete.next s t) : m.valid t := by
  obtain ⟨sb, w, _, hf, hsu, hmu⟩ := hn
  have hsEq : s.2.1 = fun i => m.deriveScalar i s.1 := congrArg Prod.fst hv
  have hmEq : s.2.2 = fun j k => m.deriveMap j s.1 k := congrArg Prod.snd hv
  apply Prod.ext
  · funext i
    have hrel := hsu i
    unfold scalarUpdateRel at hrel
    cases hkind : m.stepScalarUpd sb i with
    | recompute =>
      rw [hkind] at hrel
      exact hrel
    | frame =>
      rw [hkind] at hrel
      have hpre : s.2.1 i = m.deriveScalar i s.1 := congrFun hsEq i
      exact hrel.trans (hpre.trans (m.deriveScalar_preserved_by_frame sb (m.actor sb w) i s.1 t.1 hf hkind).symm)
    | stale =>
      have hbad := m.stepScalarPreserved sb i
      unfold scalarStepOk at hbad
      rw [hkind] at hbad
      exact Bool.noConfusion hbad
  · funext j k
    have hrel := hmu j
    unfold mapUpdateRel at hrel
    cases hkind : m.stepMapUpd sb j with
    | recomputeAll =>
      rw [hkind] at hrel
      exact congrFun hrel k
    | frameAll =>
      rw [hkind] at hrel
      have hpre : s.2.2 j = m.deriveMap j s.1 := congrFun hmEq j
      exact congrFun (hrel.trans (hpre.trans (m.deriveMap_preserved_by_frameAll sb (m.actor sb w) j s.1 t.1 hf hkind).symm)) k
    | pointUpdate =>
      rw [hkind] at hrel
      classical
      by_cases hka : k = m.actor sb w
      · subst hka
        exact hrel.1
      · have hpre : s.2.2 j k = m.deriveMap j s.1 k := congrFun (congrFun hmEq j) k
        exact (hrel.2 k hka).trans (hpre.trans (m.deriveMap_preserved_other_key sb (m.actor sb w) j s.1 t.1 hf hkind k hka).symm)
    | stale =>
      have hbad := m.stepMapPreserved sb j
      unfold mapStepOk at hbad
      rw [hkind] at hbad
      exact Bool.noConfusion hbad

private theorem scalarUpdateRel_reconstruct (sb : Fin StepCount) (i : Fin SCount) (c d : CoreState)
    (a : K) (hf : m.coreFrame sb a c d) :
    m.scalarUpdateRel sb i c d (m.deriveScalar i c) (m.deriveScalar i d) := by
  unfold scalarUpdateRel
  cases hkind : m.stepScalarUpd sb i with
  | recompute => rfl
  | frame => exact m.deriveScalar_preserved_by_frame sb a i c d hf hkind
  | stale => trivial

private theorem mapUpdateRel_reconstruct (sb : Fin StepCount) (a : K) (j : Fin MCount) (c d : CoreState)
    (hf : m.coreFrame sb a c d) :
    m.mapUpdateRel sb a j c d (m.deriveMap j c) (m.deriveMap j d) := by
  unfold mapUpdateRel
  cases hkind : m.stepMapUpd sb j with
  | recomputeAll => rfl
  | frameAll => exact m.deriveMap_preserved_by_frameAll sb a j c d hf hkind
  | pointUpdate => exact ⟨rfl, fun k hne => m.deriveMap_preserved_other_key sb a j c d hf hkind k hne⟩
  | stale => trivial

def application : PipelineRule.Application m.concrete m.reduced m.project where
  valid := m.valid
  initialValid := m.initial_valid
  closed := m.step_valid
  initial := by
    intro y
    constructor
    · rintro ⟨ib, w, hg⟩
      exact ⟨m.reconstruct y, ⟨ib, w, hg, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩
    · rintro ⟨x, ⟨ib, w, hg, _, _⟩, rfl⟩
      exact ⟨ib, w, hg⟩
  forward := by
    intro s t _ ⟨sb, w, hg, hf, _, _⟩
    exact ⟨sb, w, hg, hf⟩
  backward := by
    intro s y hv ⟨sb, w, hg, hf⟩
    have hrec : m.reconstruct s.1 = s := m.reconstruct_project_of_valid hv
    refine ⟨m.reconstruct y, ?_, rfl⟩
    rw [← hrec]
    exact ⟨sb, w, hg, hf,
      fun i => m.scalarUpdateRel_reconstruct sb i s.1 y (m.actor sb w) hf,
      fun j => m.mapUpdateRel_reconstruct sb (m.actor sb w) j s.1 y hf⟩
  observe := by
    intro s hv
    have hrec : m.reconstruct s.1 = s := m.reconstruct_project_of_valid hv
    change m.observe s.1 s.2 ↔ m.observe s.1 (m.derive s.1)
    rw [hv]

def reachProject (s : {x // Reachable m.concrete x}) : {y // Reachable m.reduced y} :=
  m.application.project s

theorem certificate :
    Certificate (reachableSystem m.concrete) (reachableSystem m.reduced) m.reachProject :=
  m.application.certificate

theorem optimization_correct :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ a, Reachable m.reduced a → m.reduced.safe a) := by
  rw [reachableSystem_safety m.concrete, reachableSystem_safety m.reduced]
  exact safety_iff m.certificate

theorem specification_correct :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ a, Reachable (withStuttering m.reduced) a → m.reduced.safe a) := by
  simpa only [stuttering_reachable_iff] using m.optimization_correct

theorem counterexample_lifts {a} (ha : Reachable m.reduced a) (bad : ¬ m.reduced.safe a) :
    ∃ s, Reachable m.concrete s ∧ m.project s = a ∧ ¬ m.concrete.safe s := by
  obtain ⟨s, _, he⟩ := reachable_backward m.certificate (reachableSystem_all m.reduced ⟨a, ha⟩)
  have hval : m.project s.val = a := congrArg Subtype.val he
  refine ⟨s.val, s.property, hval, ?_⟩
  intro good
  apply bad
  rw [← hval]
  exact (m.certificate.observe s).mp good

theorem deadlock_preserved (s : {x // Reachable m.concrete x}) :
    (¬ ∃ t, m.concrete.next s.val t) ↔ (¬ ∃ a, m.reduced.next (m.project s.val) a) := by
  have hv : m.valid s.val := m.application.valid_reachable s.property
  constructor
  · intro noStep ⟨a, ha⟩
    obtain ⟨t, ht, _⟩ := m.application.backward s.val a hv ha
    exact noStep ⟨t, ht⟩
  · intro noStep ⟨t, ht⟩
    exact noStep ⟨m.project t, m.application.forward s.val t hv ht⟩

def constrainedConcrete : ConstrainedSystem m.DState where
  toSystem := m.concrete
  initSafe s := m.initObserve s.1 s.2
  constraint s := m.constraint s.1 s.2
  actionConstraint s t := m.actionConstraint s.1 t.1 s.2 t.2
  actionSafe s t := m.actionObserve s.1 t.1 s.2 t.2

def constrainedReduced : ConstrainedSystem CoreState where
  toSystem := m.reduced
  initSafe c := m.initObserve c (m.derive c)
  constraint c := m.constraint c (m.derive c)
  actionConstraint c d := m.actionConstraint c d (m.derive c) (m.derive d)
  actionSafe c d := m.actionObserve c d (m.derive c) (m.derive d)

theorem constrained_certificate :
    ConstrainedCertificate
      (reachableConstrainedSystem m.constrainedConcrete)
      (reachableConstrainedSystem m.constrainedReduced)
      m.reachProject := by
  refine constrainedOfProjectedAction m.certificate ?_ ?_ ?_ ?_
  · intro s
    change m.initObserve s.val.1 s.val.2 ↔ m.initObserve s.val.1 (m.derive s.val.1)
    rw [m.application.valid_reachable s.property]
  · intro s
    change m.constraint s.val.1 s.val.2 ↔ m.constraint s.val.1 (m.derive s.val.1)
    rw [m.application.valid_reachable s.property]
  · intro s t
    change m.actionConstraint s.val.1 t.val.1 s.val.2 t.val.2 ↔
      m.actionConstraint s.val.1 t.val.1 (m.derive s.val.1) (m.derive t.val.1)
    rw [m.application.valid_reachable s.property, m.application.valid_reachable t.property]
  · intro s t
    change m.actionObserve s.val.1 t.val.1 s.val.2 t.val.2 ↔
      m.actionObserve s.val.1 t.val.1 (m.derive s.val.1) (m.derive t.val.1)
    rw [m.application.valid_reachable s.property, m.application.valid_reachable t.property]

theorem constrained_optimization_correct :
    ConstrainedSafe m.constrainedConcrete ↔ ConstrainedSafe m.constrainedReduced := by
  rw [reachableConstrainedSystem_safe m.constrainedConcrete, reachableConstrainedSystem_safe m.constrainedReduced]
  exact constrained_safety_iff m.constrained_certificate

theorem constrained_init_counterexample_lifts {a}
    (ha : m.constrainedReduced.initial a)
    (bad : ¬ (m.constrainedReduced.safe a ∧ m.constrainedReduced.initSafe a)) :
    ∃ s, m.constrainedConcrete.initial s ∧ m.project s = a ∧
      ¬ (m.constrainedConcrete.safe s ∧ m.constrainedConcrete.initSafe s) := by
  obtain ⟨s, hs, hp, hbad⟩ :=
    TlxOptimization.constrained_init_counterexample_lifts m.constrained_certificate (x := ⟨a, .initial ha⟩) ha bad
  exact ⟨s.val, hs, congrArg Subtype.val hp, hbad⟩

theorem constrained_step_counterexample_lifts {a b}
    (ha : AdmittedReachable m.constrainedReduced a) (hab : m.constrainedReduced.next a b)
    (bad : ¬ (m.constrainedReduced.safe b ∧ m.constrainedReduced.actionSafe a b)) :
    ∃ s t, AdmittedReachable m.constrainedConcrete s ∧ m.constrainedConcrete.next s t ∧
      m.project s = a ∧ m.project t = b ∧
      ¬ (m.constrainedConcrete.safe t ∧ m.constrainedConcrete.actionSafe s t) := by
  have hra : AdmittedReachable (reachableConstrainedSystem m.constrainedReduced) ⟨a, admitted_implies_reachable _ ha⟩ :=
    admitted_raw_to_reachableConstrained ha
  obtain ⟨s, t, hs, hst, hps, hpt, hbad⟩ :=
    TlxOptimization.constrained_step_counterexample_lifts m.constrained_certificate hra (y := ⟨b, .step (admitted_implies_reachable _ ha) hab⟩) hab bad
  exact ⟨s.val, t.val, admitted_reachableConstrained_to_raw hs, hst, congrArg Subtype.val hps, congrArg Subtype.val hpt, hbad⟩

theorem admitted_deadlock_preserved :
    (∃ s, AdmittedReachable m.constrainedConcrete s ∧ ¬ ∃ t, m.constrainedConcrete.next s t) ↔
    (∃ a, AdmittedReachable m.constrainedReduced a ∧ ¬ ∃ b, m.constrainedReduced.next a b) := by
  constructor
  · rintro ⟨s, hs, hno⟩
    have h1 := (TlxOptimization.constrained_deadlock_iff m.constrained_certificate).mp
      ⟨⟨s, admitted_implies_reachable _ hs⟩, admitted_raw_to_reachableConstrained hs, fun ⟨t, ht⟩ => hno ⟨t.val, ht⟩⟩
    obtain ⟨a, ha, hnoa⟩ := h1
    refine ⟨a.val, admitted_reachableConstrained_to_raw ha, fun ⟨b, hb⟩ => hnoa ⟨⟨b, .step a.property hb⟩, hb⟩⟩
  · rintro ⟨a, ha, hno⟩
    have h1 := (TlxOptimization.constrained_deadlock_iff m.constrained_certificate).mpr
      ⟨⟨a, admitted_implies_reachable _ ha⟩, admitted_raw_to_reachableConstrained ha, fun ⟨b, hb⟩ => hno ⟨b.val, hb⟩⟩
    obtain ⟨s, hs, hnos⟩ := h1
    refine ⟨s.val, admitted_reachableConstrained_to_raw hs, fun ⟨t, ht⟩ => hnos ⟨⟨t, .step s.property ht⟩, ht⟩⟩

end Model

/-- Safety corollary for any composed reachable certificate
    `c : Certificate (reachableSystem b) (reachableSystem a) p` produced by
    `TlxOptimization.compose` over a `DerivedStateRule` stage followed by
    downstream stages. -/
theorem reachable_optimization_correct {S A : Type} {b : System S} {a : System A}
    {p : {x // Reachable b x} → {y // Reachable a y}}
    (c : Certificate (reachableSystem b) (reachableSystem a) p) :
    (∀ s, Reachable b s → b.safe s) ↔ (∀ t, Reachable a t → a.safe t) := by
  rw [reachableSystem_safety b, reachableSystem_safety a]
  exact safety_iff c

end
end TlxOptimization.DerivedStateRule

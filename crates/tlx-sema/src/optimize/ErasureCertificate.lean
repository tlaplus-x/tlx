/- Connected deletion of unobserved state. The emitted transfers are total:
   literals, old-state copies and frames. Retained transitions and observations
   cannot inspect hidden state. No preservation obligations are premises.

   Provides both:
   - `ErasureRule.Model` for flat product states `C × H` (reused by
     `ErasedTemporalCertificate` and sequential `GeneratedSequential*` bridges), and
   - `ErasureRule.RecordModel` for inductive nested fixed-schema records with
     kernel-checked schema conformance (`schema_invariant`), path projection &
     reconstruction (`project_reconstruct`, `reconstruct_project_valid`,
     `extract_reconstruct`), live-sibling read preservation
     (`live_sibling_reads_original`), `DOMAIN` preservation (`domain_preserved`),
     and shadowed-term definedness under original guards
     (`shadowed_init_defined`, `shadowed_step_defined`). -/
namespace TlxOptimization.ErasureRule

structure Model (C H W : Type) where
  initial : C → W → Prop
  seed : C → W → H
  step : C → C → W → Prop
  update : C → C → W → H → H
  observe : C → Prop
  initObserve : C → Prop := fun _ => True
  constraint : C → Prop := fun _ => True
  actionConstraint : C → C → Prop := fun _ _ => True
  actionObserve : C → C → Prop := fun _ _ => True

namespace Model
variable {C H W : Type} (m : Model C H W)
def concrete : System (C × H) where
  initial s := ∃ w, m.initial s.1 w ∧ s.2 = m.seed s.1 w
  next s t := ∃ w, m.step s.1 t.1 w ∧ t.2 = m.update s.1 t.1 w s.2
  safe s := m.observe s.1

def reduced : System C where
  initial c := ∃ w, m.initial c w
  next c d := ∃ w, m.step c d w
  safe c := m.observe c

def project (_m : Model C H W) (s : C × H) : C := s.1

theorem certificate : Certificate m.concrete m.reduced m.project := by
  constructor
  · intro a
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨(a, m.seed a w), ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨s, ⟨w, hw, _⟩, rfl⟩
      exact ⟨w, hw⟩
  · intro s a
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨(a, m.update s.1 a w s.2), ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨t, ⟨w, hw, _⟩, rfl⟩
      exact ⟨w, hw⟩
  · intro s; rfl

theorem optimization_correct :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ a, Reachable m.reduced a → m.reduced.safe a) := safety_iff m.certificate

theorem specification_correct :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ a, Reachable (withStuttering m.reduced) a → m.reduced.safe a) := by
  simpa only [stuttering_reachable_iff] using m.optimization_correct

theorem counterexample_lifts {a} (ha : Reachable m.reduced a) (bad : ¬ m.reduced.safe a) :
    ∃ s, Reachable m.concrete s ∧ m.project s = a ∧ ¬ m.concrete.safe s := by
  obtain ⟨s, hs, he⟩ := reachable_backward m.certificate ha
  refine ⟨s, hs, he, ?_⟩
  intro good
  apply bad
  rw [← he]
  exact (m.certificate.observe s).mp good

theorem deadlock_preserved (s : C × H) :
    (¬ ∃ t, m.concrete.next s t) ↔ (¬ ∃ a, m.reduced.next (m.project s) a) := by
  constructor
  · intro noStep ⟨a, ha⟩
    obtain ⟨t, ht, _⟩ := (m.certificate.next s a).mp ha
    exact noStep ⟨t, ht⟩
  · intro noStep ⟨t, ht⟩
    exact noStep ⟨m.project t, (m.certificate.next s (m.project t)).mpr ⟨t, ht, rfl⟩⟩

def constrainedConcrete : ConstrainedSystem (C × H) where
  toSystem := m.concrete
  initSafe s := m.initObserve s.1
  constraint s := m.constraint s.1
  actionConstraint s t := m.actionConstraint s.1 t.1
  actionSafe s t := m.actionObserve s.1 t.1

def constrainedReduced : ConstrainedSystem C where
  toSystem := m.reduced
  initSafe c := m.initObserve c
  constraint c := m.constraint c
  actionConstraint c d := m.actionConstraint c d
  actionSafe c d := m.actionObserve c d

theorem constrained_certificate :
    ConstrainedCertificate m.constrainedConcrete m.constrainedReduced m.project := by
  refine ⟨m.certificate.initial, m.certificate.next, m.certificate.observe, fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_⟩
  · intro s a
    constructor
    · rintro ⟨⟨w, hw⟩, hc, hac⟩
      exact ⟨(a, m.update s.1 a w s.2), ⟨w, hw, rfl⟩, hc, hac, rfl⟩
    · rintro ⟨t, ⟨w, hw, _⟩, hc, hac, rfl⟩
      exact ⟨⟨w, hw⟩, hc, hac⟩
  · intro s a
    constructor
    · intro h ⟨w, hw⟩
      exact h (a, m.update s.1 a w s.2) ⟨w, hw, rfl⟩ rfl
    · intro h t ⟨w, hw, _⟩ rfl
      exact h ⟨w, hw⟩

/- Equivariance and orbit-quotient composition for any product action
   `g • (c, h) = (actC g c, actH g h)` on `C × H`: projecting out `H` commutes
   definitionally with `actC`, so every automorphism of `m.concrete` descends
   to an automorphism of `m.reduced` and composes with `m.certificate`. -/
theorem project_equivariant {G : Type} (actC : G → C → C) (actH : G → H → H)
    (g : G) (s : C × H) :
    m.project (actC g s.1, actH g s.2) = actC g (m.project s) := rfl

theorem reduced_automorphism_of_concrete {G : Type} (actC : G → C → C) (actH : G → H → H)
    (h0 : H) (g : G)
    (hInit : ∀ s, m.concrete.initial s → m.concrete.initial (actC g s.1, actH g s.2))
    (hNext : ∀ s t, m.concrete.next s t → m.concrete.next (actC g s.1, actH g s.2) (actC g t.1, actH g t.2))
    (hSafe : ∀ s, m.concrete.safe (actC g s.1, actH g s.2) ↔ m.concrete.safe s) :
    (∀ c, m.reduced.initial c → m.reduced.initial (actC g c)) ∧
    (∀ c d, m.reduced.next c d → m.reduced.next (actC g c) (actC g d)) ∧
    (∀ c, m.reduced.safe (actC g c) ↔ m.reduced.safe c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c ⟨w, hw⟩
    obtain ⟨w', hw', _⟩ := hInit (c, m.seed c w) ⟨w, hw, rfl⟩
    exact ⟨w', hw'⟩
  · intro c d ⟨w, hw⟩
    obtain ⟨w', hw', _⟩ := hNext (c, h0) (d, m.update c d w h0) ⟨w, hw, rfl⟩
    exact ⟨w', hw'⟩
  · intro c
    exact hSafe (c, h0)

end Model

/-! ### Inductive nested fixed-schema records and shadowed-term definedness -/

abbrev FieldPath := List String

/-- Every shadowed expression evaluated eagerly on a concrete branch yields
    `some v` (defined under the original guards) rather than failing (`none`). -/
def allDefined {V : Type} : List (Option V) → Prop
  | [] => True
  | none :: _ => False
  | some _ :: rest => allDefined rest

def assocLookup {α : Type} : List (String × α) → String → Option α
  | [], _ => none
  | (k', v) :: rest, k => if k' = k then some v else assocLookup rest k

def hasKey {α : Type} : List (String × α) → String → Bool
  | [], _ => false
  | (k', _) :: rest, k => decide (k' = k) || hasKey rest k

def uniqueKeys {α : Type} : List (String × α) → Bool
  | [] => true
  | (k, _) :: rest => !hasKey rest k && uniqueKeys rest

theorem assocLookup_none_of_not_hasKey {α : Type} :
    ∀ (xs : List (String × α)) (k : String), hasKey xs k = false → assocLookup xs k = none
  | [], _, _ => rfl
  | (k', _) :: rest, k, h => by
      simp only [hasKey, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      simp only [assocLookup, h.1, ↓reduceIte]
      exact assocLookup_none_of_not_hasKey rest k h.2

/-- Inductive retention-annotated fixed-schema record prefix tree. Each leaf
    is annotated with whether it is retained (`live = true`) in the projected
    visited-state key or erased (`live = false`) into the hidden slot vector. -/
inductive RecordSchema where
  | leaf (live : Bool)
  | record (fields : List (String × RecordSchema))

/-- Concrete nested record tree value over leaf domain `V`. -/
inductive RVal (V : Type) where
  | leaf (val : V)
  | record (fields : List (String × RVal V))

mutual
  def RecordSchema.hasLive : RecordSchema → Bool
    | .leaf b => b
    | .record fs => hasLiveFields fs

  def hasLiveFields : List (String × RecordSchema) → Bool
    | [] => false
    | (_, c) :: rest => c.hasLive || hasLiveFields rest
end

mutual
  def RecordSchema.hasDead : RecordSchema → Bool
    | .leaf b => !b
    | .record fs => hasDeadFields fs

  def hasDeadFields : List (String × RecordSchema) → Bool
    | [] => false
    | (_, c) :: rest => c.hasDead || hasDeadFields rest
end

mutual
  def RecordSchema.wellFormed : RecordSchema → Bool
    | .leaf _ => true
    | .record fs => !fs.isEmpty && uniqueKeys fs && wellFormedFields fs

  def wellFormedFields : List (String × RecordSchema) → Bool
    | [] => true
    | (_, c) :: rest => c.wellFormed && wellFormedFields rest
end

mutual
  def RecordSchema.projected : RecordSchema → RecordSchema
    | .leaf b => .leaf b
    | .record fs => .record (projectedFields fs)

  def projectedFields : List (String × RecordSchema) → List (String × RecordSchema)
    | [] => []
    | (k, c) :: rest =>
        if c.hasLive then (k, c.projected) :: projectedFields rest
        else projectedFields rest
end

def RecordSchema.lookupPath : RecordSchema → FieldPath → Option RecordSchema
  | s, [] => some s
  | .record fs, k :: rest =>
      match assocLookup fs k with
      | some c => c.lookupPath rest
      | none => none
  | .leaf _, _ :: _ => none

def RecordSchema.keysAt (s : RecordSchema) (p : FieldPath) : Option (List String) :=
  match s.lookupPath p with
  | some (.record fs) => some (fs.map Prod.fst)
  | _ => none

def RecordSchema.isLiveLeaf (s : RecordSchema) (p : FieldPath) : Bool :=
  match s.lookupPath p with
  | some (.leaf true) => true
  | _ => false

def RecordSchema.isDeadLeaf (s : RecordSchema) (p : FieldPath) : Bool :=
  match s.lookupPath p with
  | some (.leaf false) => true
  | _ => false

theorem isLiveLeaf_iff (s : RecordSchema) (p : FieldPath) :
    s.isLiveLeaf p = true ↔ s.lookupPath p = some (.leaf true) := by
  unfold RecordSchema.isLiveLeaf
  cases s.lookupPath p with
  | none => simp
  | some sub =>
      cases sub with
      | leaf b => cases b <;> simp
      | record _ => simp

theorem isDeadLeaf_iff (s : RecordSchema) (p : FieldPath) :
    s.isDeadLeaf p = true ↔ s.lookupPath p = some (.leaf false) := by
  unfold RecordSchema.isDeadLeaf
  cases s.lookupPath p with
  | none => simp
  | some sub =>
      cases sub with
      | leaf b => cases b <;> simp
      | record _ => simp

mutual
  def conforms {V : Type} : RecordSchema → RVal V → Prop
    | .leaf _, .leaf _ => True
    | .record sfs, .record vfs => conformsFields sfs vfs
    | _, _ => False

  def conformsFields {V : Type} : List (String × RecordSchema) → List (String × RVal V) → Prop
    | [], [] => True
    | (sk, sc) :: srest, (vk, vc) :: vrest =>
        sk = vk ∧ conforms sc vc ∧ conformsFields srest vrest
    | _, _ => False
end

mutual
  def projectVal {V : Type} : RecordSchema → RVal V → RVal V
    | .leaf _, v => v
    | .record sfs, .record vfs => .record (projectFields sfs vfs)
    | .record _, v => v

  def projectFields {V : Type} : List (String × RecordSchema) → List (String × RVal V) → List (String × RVal V)
    | [], _ => []
    | (_, sc) :: srest, (vk, vc) :: vrest =>
        if sc.hasLive then (vk, projectVal sc vc) :: projectFields srest vrest
        else projectFields srest vrest
    | _, [] => []
end

mutual
  def buildDeadVal {V : Type} (deadVal : FieldPath → V) (pfx : FieldPath) : RecordSchema → RVal V
    | .leaf _ => .leaf (deadVal pfx)
    | .record sfs => .record (buildDeadFields deadVal pfx sfs)

  def buildDeadFields {V : Type} (deadVal : FieldPath → V) (pfx : FieldPath) :
      List (String × RecordSchema) → List (String × RVal V)
    | [] => []
    | (sk, sc) :: srest => (sk, buildDeadVal deadVal (pfx ++ [sk]) sc) :: buildDeadFields deadVal pfx srest
end

mutual
  def reconstructVal {V : Type} (deadVal : FieldPath → V) (pfx : FieldPath) :
      RecordSchema → RVal V → RVal V
    | .leaf true, pv => pv
    | .leaf false, _ => .leaf (deadVal pfx)
    | .record sfs, .record pfs => .record (reconstructFields deadVal pfx sfs pfs)
    | .record sfs, _ => .record (reconstructFields deadVal pfx sfs [])

  def reconstructFields {V : Type} (deadVal : FieldPath → V) (pfx : FieldPath) :
      List (String × RecordSchema) → List (String × RVal V) → List (String × RVal V)
    | [], _ => []
    | (sk, sc) :: srest, pfs =>
        if sc.hasLive then
          match pfs with
          | (_, pc) :: prest =>
              (sk, reconstructVal deadVal (pfx ++ [sk]) sc pc) :: reconstructFields deadVal pfx srest prest
          | [] =>
              (sk, reconstructVal deadVal (pfx ++ [sk]) sc (.record [])) :: reconstructFields deadVal pfx srest []
        else
          (sk, buildDeadVal deadVal (pfx ++ [sk]) sc) :: reconstructFields deadVal pfx srest pfs
end

def RVal.lookupPath {V : Type} : RVal V → FieldPath → Option (RVal V)
  | v, [] => some v
  | .record fs, k :: rest =>
      match assocLookup fs k with
      | some c => c.lookupPath rest
      | none => none
  | .leaf _, _ :: _ => none

def RVal.lookupLeaf {V : Type} (v : RVal V) (p : FieldPath) : Option V :=
  match v.lookupPath p with
  | some (.leaf x) => some x
  | _ => none

def RVal.domAt {V : Type} (v : RVal V) (p : FieldPath) : Option (List String) :=
  match v.lookupPath p with
  | some (.record fs) => some (fs.map Prod.fst)
  | _ => none

mutual
  def mapRVal {V : Type} (f : V → V) : RVal V → RVal V
    | .leaf x => .leaf (f x)
    | .record fs => .record (mapRValFields f fs)

  def mapRValFields {V : Type} (f : V → V) : List (String × RVal V) → List (String × RVal V)
    | [] => []
    | (k, v) :: rest => (k, mapRVal f v) :: mapRValFields f rest
end

theorem conformsFields_keys {V : Type} :
    ∀ {sfs : List (String × RecordSchema)} {vfs : List (String × RVal V)},
    conformsFields sfs vfs → vfs.map Prod.fst = sfs.map Prod.fst
  | [], [], _ => rfl
  | (_, _) :: _, (vk, _) :: _, ⟨hk, _, hrest⟩ => by
      simp only [List.map_cons, hk]
      exact congrArg (vk :: ·) (conformsFields_keys hrest)

theorem assocLookup_conformsFields {V : Type} :
    ∀ {sfs : List (String × RecordSchema)} {vfs : List (String × RVal V)},
    conformsFields sfs vfs → ∀ k : String,
    (assocLookup sfs k = none ∧ assocLookup vfs k = none) ∨
    (∃ sc vc, assocLookup sfs k = some sc ∧ assocLookup vfs k = some vc ∧ conforms sc vc)
  | [], [], _, _ => Or.inl ⟨rfl, rfl⟩
  | (sk, sc) :: srest, (vk, vc) :: vrest, ⟨hk, hc, hrest⟩, k => by
      subst hk
      simp only [assocLookup]
      split
      · exact Or.inr ⟨sc, vc, rfl, rfl, hc⟩
      · exact assocLookup_conformsFields hrest k

theorem lookupPath_conforms {V : Type} :
    ∀ (p : FieldPath) {s : RecordSchema} {v : RVal V},
    conforms s v →
    (s.lookupPath p = none ∧ v.lookupPath p = none) ∨
    (∃ sc vc, s.lookupPath p = some sc ∧ v.lookupPath p = some vc ∧ conforms sc vc)
  | [], s, v, h => Or.inr ⟨s, v, rfl, rfl, h⟩
  | k :: rest, .record sfs, .record vfs, h => by
      simp only [RecordSchema.lookupPath, RVal.lookupPath]
      rcases assocLookup_conformsFields h k with ⟨hs, hv⟩ | ⟨sc, vc, hs, hv, hc⟩
      · rw [hs, hv]; exact Or.inl ⟨rfl, rfl⟩
      · rw [hs, hv]; exact lookupPath_conforms rest hc
  | _ :: _, .leaf _, .leaf _, _ => Or.inl ⟨rfl, rfl⟩

/-- `DOMAIN` preservation at every interior path `p` of any schema-conforming
    nested record: the key set is determined solely by the inductive schema. -/
theorem domAt_eq_schemaKeys {V : Type} {s : RecordSchema} {v : RVal V}
    (hc : conforms s v) (p : FieldPath) :
    v.domAt p = s.keysAt p := by
  simp only [RVal.domAt, RecordSchema.keysAt]
  rcases lookupPath_conforms p hc with ⟨hs, hv⟩ | ⟨sc, vc, hs, hv, hsub⟩
  · rw [hs, hv]
  · rw [hs, hv]
    cases sc <;> cases vc <;> simp only [conforms] at hsub ⊢
    · exact congrArg some (conformsFields_keys hsub)

theorem lookupPath_some_leaf_true_hasLive :
    ∀ (p : FieldPath) {s : RecordSchema},
    s.lookupPath p = some (.leaf true) → s.hasLive = true
  | [], .leaf true, _ => rfl
  | k :: rest, .record fs, h => by
      simp only [RecordSchema.lookupPath] at h
      cases hlu : assocLookup fs k with
      | none => rw [hlu] at h; cases h
      | some c =>
          rw [hlu] at h
          have hc := lookupPath_some_leaf_true_hasLive rest h
          exact hasLiveFields_of_lookup hlu hc
where
  hasLiveFields_of_lookup :
      ∀ {fs : List (String × RecordSchema)} {k : String} {c : RecordSchema},
      assocLookup fs k = some c → c.hasLive = true → hasLiveFields fs = true
    | (_, _) :: _, _, _, hlu, hc => by
        simp only [assocLookup] at hlu
        simp only [hasLiveFields]
        split at hlu
        · cases hlu; simp [hc]
        · simp [hasLiveFields_of_lookup hlu hc]

mutual
  theorem projectVal_conforms {V : Type} :
      ∀ {s : RecordSchema} {v : RVal V},
      conforms s v → conforms s.projected (projectVal s v)
    | .leaf _, .leaf _, _ => trivial
    | .record _, .record _, h => projectFields_conforms h

  theorem projectFields_conforms {V : Type} :
      ∀ {sfs : List (String × RecordSchema)} {vfs : List (String × RVal V)},
      conformsFields sfs vfs → conformsFields (projectedFields sfs) (projectFields sfs vfs)
    | [], [], _ => trivial
    | (_, sc) :: _, (_, _) :: _, ⟨hk, hc, hrest⟩ => by
        simp only [projectedFields, projectFields]
        cases hlive : sc.hasLive
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact projectFields_conforms hrest
        · simp only [↓reduceIte, conformsFields]
          exact ⟨hk, projectVal_conforms hc, projectFields_conforms hrest⟩
end

mutual
  theorem buildDeadVal_conforms {V : Type} (deadVal : FieldPath → V) (pfx : FieldPath) :
      ∀ (s : RecordSchema), conforms s (buildDeadVal deadVal pfx s)
    | .leaf _ => trivial
    | .record sfs => buildDeadFields_conforms deadVal pfx sfs

  theorem buildDeadFields_conforms {V : Type} (deadVal : FieldPath → V) (pfx : FieldPath) :
      ∀ (sfs : List (String × RecordSchema)), conformsFields sfs (buildDeadFields deadVal pfx sfs)
    | [] => trivial
    | (sk, sc) :: srest =>
        ⟨rfl, buildDeadVal_conforms deadVal (pfx ++ [sk]) sc, buildDeadFields_conforms deadVal pfx srest⟩
end

mutual
  theorem reconstructVal_conforms {V : Type} (deadVal : FieldPath → V) (pfx : FieldPath) :
      ∀ {s : RecordSchema} {pv : RVal V},
      conforms s.projected pv → conforms s (reconstructVal deadVal pfx s pv)
    | .leaf true, .leaf _, _ => trivial
    | .leaf false, _, _ => trivial
    | .record _, .record _, h => reconstructFields_conforms deadVal pfx h

  theorem reconstructFields_conforms {V : Type} (deadVal : FieldPath → V) (pfx : FieldPath) :
      ∀ {sfs : List (String × RecordSchema)} {pfs : List (String × RVal V)},
      conformsFields (projectedFields sfs) pfs →
      conformsFields sfs (reconstructFields deadVal pfx sfs pfs)
    | [], [], _ => trivial
    | (sk, sc) :: srest, pfs, h => by
        simp only [projectedFields] at h
        simp only [reconstructFields]
        cases hlive : sc.hasLive
        · simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact ⟨rfl, buildDeadVal_conforms deadVal (pfx ++ [sk]) sc, reconstructFields_conforms deadVal pfx h⟩
        · simp only [hlive, ↓reduceIte] at h ⊢
          cases pfs with
          | nil => cases h
          | cons hd tl =>
              rcases hd with ⟨pk, pc⟩
              rcases h with ⟨_, hpc, hrest⟩
              exact ⟨rfl, reconstructVal_conforms deadVal (pfx ++ [sk]) hpc, reconstructFields_conforms deadVal pfx hrest⟩
end

mutual
  theorem project_reconstruct {V : Type} (deadVal : FieldPath → V) (pfx : FieldPath) :
      ∀ {s : RecordSchema} {pv : RVal V},
      s.hasLive = true → conforms s.projected pv →
      projectVal s (reconstructVal deadVal pfx s pv) = pv
    | .leaf true, .leaf _, _, _ => rfl
    | .record _, .record _, _, h =>
        congrArg RVal.record (projectFields_reconstruct deadVal pfx h)

  theorem projectFields_reconstruct {V : Type} (deadVal : FieldPath → V) (pfx : FieldPath) :
      ∀ {sfs : List (String × RecordSchema)} {pfs : List (String × RVal V)},
      conformsFields (projectedFields sfs) pfs →
      projectFields sfs (reconstructFields deadVal pfx sfs pfs) = pfs
    | [], [], _ => rfl
    | (sk, sc) :: srest, pfs, h => by
        simp only [projectedFields] at h
        simp only [reconstructFields]
        cases hlive : sc.hasLive
        · simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h ⊢
          simp only [projectFields, hlive, Bool.false_eq_true, ↓reduceIte]
          exact projectFields_reconstruct deadVal pfx h
        · simp only [hlive, ↓reduceIte] at h ⊢
          cases pfs with
          | nil => cases h
          | cons hd tl =>
              rcases hd with ⟨pk, pc⟩
              rcases h with ⟨hk, hpc, hrest⟩
              subst hk
              simp only [projectFields, hlive, ↓reduceIte]
              rw [project_reconstruct deadVal (pfx ++ [sk]) hlive hpc,
                  projectFields_reconstruct deadVal pfx hrest]
end

/-- Live-sibling read preservation: projecting out all dead nested leaves
    leaves every live leaf lookup identical to reading the concrete record. -/
theorem lookupLeaf_project_live {V : Type} :
    ∀ (p : FieldPath) {s : RecordSchema} {v : RVal V},
    conforms s v → s.isLiveLeaf p = true →
    (projectVal s v).lookupLeaf p = v.lookupLeaf p
  | [], .leaf true, .leaf _, _, _ => rfl
  | [], .leaf false, .leaf _, _, hlive => by cases hlive
  | [], .record _, .record _, _, hlive => by cases hlive
  | k :: rest, .record sfs, .record vfs, h, hlive => by
      rw [isLiveLeaf_iff] at hlive
      simp only [RecordSchema.lookupPath] at hlive
      cases hlu : assocLookup sfs k with
      | none => rw [hlu] at hlive; cases hlive
      | some sc =>
          rw [hlu] at hlive
          have hscLive : sc.hasLive = true := lookupPath_some_leaf_true_hasLive rest hlive
          simp only [projectVal, RVal.lookupLeaf, RVal.lookupPath]
          obtain ⟨vc, hvc, hconf, hpv⟩ := lookup_projectFields h hlu hscLive
          rw [hvc, hpv]
          have hisLive : sc.isLiveLeaf rest = true := (isLiveLeaf_iff sc rest).mpr hlive
          exact lookupLeaf_project_live rest hconf hisLive
  | _ :: _, .leaf _, .leaf _, _, hlive => by cases hlive
where
  lookup_projectFields :
      ∀ {sfs : List (String × RecordSchema)} {vfs : List (String × RVal V)} {k : String} {sc : RecordSchema},
      conformsFields sfs vfs → assocLookup sfs k = some sc → sc.hasLive = true →
      ∃ vc, assocLookup vfs k = some vc ∧ conforms sc vc ∧ assocLookup (projectFields sfs vfs) k = some (projectVal sc vc)
    | (sk, sc') :: srest, (vk, vc') :: vrest, k, sc, ⟨hk, hc, hrest⟩, hlu, hscLive => by
        subst hk
        simp only [assocLookup] at hlu ⊢
        simp only [projectFields]
        by_cases heq : sk = k
        · subst heq
          simp only [↓reduceIte, Option.some.injEq] at hlu
          subst hlu
          simp only [hscLive, ↓reduceIte, assocLookup]
          exact ⟨vc', rfl, hc, rfl⟩
        · simp only [heq, ↓reduceIte] at hlu ⊢
          obtain ⟨vc, hvc, hconf, hpv⟩ := lookup_projectFields hrest hlu hscLive
          cases sc'.hasLive
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨vc, hvc, hconf, hpv⟩
          · simp only [↓reduceIte, assocLookup, heq]
            exact ⟨vc, hvc, hconf, hpv⟩

theorem lookupLeaf_buildDeadVal {V : Type} (deadVal : FieldPath → V) :
    ∀ (p pfx : FieldPath) {s : RecordSchema} {b : Bool},
    s.lookupPath p = some (.leaf b) →
    (buildDeadVal deadVal pfx s).lookupLeaf p = some (deadVal (pfx ++ p))
  | [], pfx, .leaf _, _, _ => by simp [buildDeadVal, RVal.lookupLeaf, RVal.lookupPath]
  | k :: rest, pfx, .record sfs, _, h => by
      simp only [RecordSchema.lookupPath] at h
      cases hlu : assocLookup sfs k with
      | none => rw [hlu] at h; cases h
      | some sc =>
          rw [hlu] at h
          simp only [buildDeadVal, RVal.lookupLeaf, RVal.lookupPath]
          rw [lookup_buildDeadFields deadVal pfx hlu]
          have ih := lookupLeaf_buildDeadVal deadVal rest (pfx ++ [k]) h
          simpa [RVal.lookupLeaf, List.append_assoc] using ih
  | _ :: _, _, .leaf _, _, h => by simp [RecordSchema.lookupPath] at h
where
  lookup_buildDeadFields (deadVal : FieldPath → V) (pfx : FieldPath) :
      ∀ {sfs : List (String × RecordSchema)} {k : String} {sc : RecordSchema},
      assocLookup sfs k = some sc →
      assocLookup (buildDeadFields deadVal pfx sfs) k = some (buildDeadVal deadVal (pfx ++ [k]) sc)
    | (sk, sc') :: srest, k, sc, hlu => by
        simp only [assocLookup, buildDeadFields] at hlu ⊢
        by_cases heq : sk = k
        · subst heq
          simp only [↓reduceIte, Option.some.injEq] at hlu
          subst hlu
          simp
        · simp only [heq, ↓reduceIte] at hlu ⊢
          exact lookup_buildDeadFields deadVal pfx hlu

theorem lookupLeaf_reconstruct_dead {V : Type} (deadVal : FieldPath → V) :
    ∀ (p pfx : FieldPath) {s : RecordSchema} {pv : RVal V},
    conforms s.projected pv → s.isDeadLeaf p = true →
    (reconstructVal deadVal pfx s pv).lookupLeaf p = some (deadVal (pfx ++ p))
  | [], pfx, .leaf false, _, _, _ => by
      simp [reconstructVal, RVal.lookupLeaf, RVal.lookupPath]
  | [], _, .leaf true, _, _, hdead => by cases hdead
  | [], _, .record _, _, _, hdead => by cases hdead
  | k :: rest, pfx, .record sfs, .record pfs, h, hdead => by
      rw [isDeadLeaf_iff] at hdead
      simp only [RecordSchema.lookupPath] at hdead
      cases hlu : assocLookup sfs k with
      | none => rw [hlu] at hdead; cases hdead
      | some sc =>
          rw [hlu] at hdead
          simp only [reconstructVal, RVal.lookupLeaf, RVal.lookupPath]
          rcases lookup_reconstructFields deadVal pfx h hlu with hdeadBranch | ⟨pc, hpc, hrec⟩
          · rw [hdeadBranch]
            have ih := lookupLeaf_buildDeadVal deadVal rest (pfx ++ [k]) hdead
            simpa [RVal.lookupLeaf, List.append_assoc] using ih
          · rw [hrec]
            have hisDead : sc.isDeadLeaf rest = true := (isDeadLeaf_iff sc rest).mpr hdead
            have ih := lookupLeaf_reconstruct_dead deadVal rest (pfx ++ [k]) hpc hisDead
            simpa [RVal.lookupLeaf, List.append_assoc] using ih
  | _ :: _, _, .leaf _, _, _, hdead => by cases hdead
where
  lookup_reconstructFields (deadVal : FieldPath → V) (pfx : FieldPath) :
      ∀ {sfs : List (String × RecordSchema)} {pfs : List (String × RVal V)} {k : String} {sc : RecordSchema},
      conformsFields (projectedFields sfs) pfs → assocLookup sfs k = some sc →
      (assocLookup (reconstructFields deadVal pfx sfs pfs) k = some (buildDeadVal deadVal (pfx ++ [k]) sc)) ∨
      (∃ pc, conforms sc.projected pc ∧
        assocLookup (reconstructFields deadVal pfx sfs pfs) k = some (reconstructVal deadVal (pfx ++ [k]) sc pc))
    | (sk, sc') :: srest, pfs, k, sc, h, hlu => by
        simp only [projectedFields] at h
        simp only [assocLookup] at hlu
        simp only [reconstructFields]
        cases hlive : sc'.hasLive
        · simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h ⊢
          simp only [assocLookup]
          by_cases heq : sk = k
          · subst heq
            simp only [↓reduceIte, Option.some.injEq] at hlu
            subst hlu
            exact Or.inl (by simp)
          · simp only [heq, ↓reduceIte] at hlu ⊢
            exact lookup_reconstructFields deadVal pfx h hlu
        · simp only [hlive, ↓reduceIte] at h ⊢
          cases pfs with
          | nil => cases h
          | cons hd tl =>
              rcases hd with ⟨pk, pc⟩
              rcases h with ⟨_, hpc, hrest⟩
              simp only [assocLookup]
              by_cases heq : sk = k
              · subst heq
                simp only [↓reduceIte, Option.some.injEq] at hlu
                subst hlu
                exact Or.inr ⟨pc, hpc, by simp⟩
              · simp only [heq, ↓reduceIte] at hlu ⊢
                exact lookup_reconstructFields deadVal pfx hrest hlu

theorem lookupLeaf_some_of_conforms {V : Type} :
    ∀ (p : FieldPath) {s : RecordSchema} {v : RVal V} {b : Bool},
    conforms s v → s.lookupPath p = some (.leaf b) → ∃ x : V, v.lookupLeaf p = some x
  | p, s, v, _, hc, hlu => by
      rcases lookupPath_conforms p hc with ⟨hs, _⟩ | ⟨sc, vc, hs, hv, hsub⟩
      · rw [hlu] at hs; cases hs
      · rw [hlu] at hs
        cases Option.some.inj hs
        cases vc with
        | leaf x => exact ⟨x, by simp [RVal.lookupLeaf, hv]⟩
        | record _ => cases hsub

private theorem deadLeaf_match_head {V : Type} (deadVal : FieldPath → V) (pfx : FieldPath)
    {sk : String} {sc : RecordSchema} {srest : List (String × RecordSchema)}
    {vc : RVal V} {vrest : List (String × RVal V)}
    (hmatch : ∀ q, (RecordSchema.record ((sk, sc) :: srest)).isDeadLeaf q = true →
      (RVal.record ((sk, vc) :: vrest)).lookupLeaf q = some (deadVal (pfx ++ q))) :
    ∀ q, sc.isDeadLeaf q = true → vc.lookupLeaf q = some (deadVal ((pfx ++ [sk]) ++ q)) := by
  intro q hq
  have hq' : (RecordSchema.record ((sk, sc) :: srest)).isDeadLeaf (sk :: q) = true := by
    rw [isDeadLeaf_iff] at hq ⊢
    simp only [RecordSchema.lookupPath, assocLookup, ↓reduceIte]
    exact hq
  have hm := hmatch (sk :: q) hq'
  simp only [RVal.lookupLeaf, RVal.lookupPath, assocLookup, ↓reduceIte] at hm
  simpa [RVal.lookupLeaf, List.append_assoc] using hm

private theorem deadLeaf_match_tail {V : Type} (deadVal : FieldPath → V) (pfx : FieldPath)
    {sk : String} {sc : RecordSchema} {srest : List (String × RecordSchema)}
    {vc : RVal V} {vrest : List (String × RVal V)}
    (hnot : hasKey srest sk = false)
    (hmatch : ∀ q, (RecordSchema.record ((sk, sc) :: srest)).isDeadLeaf q = true →
      (RVal.record ((sk, vc) :: vrest)).lookupLeaf q = some (deadVal (pfx ++ q))) :
    ∀ q, (RecordSchema.record srest).isDeadLeaf q = true →
      (RVal.record vrest).lookupLeaf q = some (deadVal (pfx ++ q)) := by
  intro q hq
  cases q with
  | nil => cases hq
  | cons k' rest' =>
      have hne : sk ≠ k' := by
        intro heq; subst heq
        rw [isDeadLeaf_iff] at hq
        simp only [RecordSchema.lookupPath] at hq
        rw [assocLookup_none_of_not_hasKey srest sk hnot] at hq
        cases hq
      have hq' : (RecordSchema.record ((sk, sc) :: srest)).isDeadLeaf (k' :: rest') = true := by
        rw [isDeadLeaf_iff] at hq ⊢
        simp only [RecordSchema.lookupPath, assocLookup, hne, ↓reduceIte]
        exact hq
      have hm := hmatch (k' :: rest') hq'
      simpa [RVal.lookupLeaf, RVal.lookupPath, assocLookup, hne] using hm

mutual
  theorem buildDeadVal_eq_of_conforms {V : Type} (deadVal : FieldPath → V) (pfx : FieldPath) :
      ∀ {s : RecordSchema} {v : RVal V},
      s.wellFormed = true → s.hasLive = false → conforms s v →
      (∀ q, s.isDeadLeaf q = true → v.lookupLeaf q = some (deadVal (pfx ++ q))) →
      buildDeadVal deadVal pfx s = v
    | .leaf false, .leaf x, _, _, _, hmatch => by
        have hm := hmatch [] rfl
        simp only [RVal.lookupLeaf, RVal.lookupPath, List.append_nil, Option.some.injEq] at hm
        simp [buildDeadVal, hm]
    | .record _, .record _, hwf, hnl, hconf, hmatch => by
        simp only [RecordSchema.wellFormed, Bool.and_eq_true, Bool.not_eq_true'] at hwf
        simp only [RecordSchema.hasLive] at hnl
        exact congrArg RVal.record
          (buildDeadFields_eq_of_conforms deadVal pfx hwf.1.2 hwf.2 hnl hconf hmatch)

  theorem buildDeadFields_eq_of_conforms {V : Type} (deadVal : FieldPath → V) (pfx : FieldPath) :
      ∀ {sfs : List (String × RecordSchema)} {vfs : List (String × RVal V)},
      uniqueKeys sfs = true → wellFormedFields sfs = true → hasLiveFields sfs = false →
      conformsFields sfs vfs →
      (∀ q, (RecordSchema.record sfs).isDeadLeaf q = true →
        (RVal.record vfs).lookupLeaf q = some (deadVal (pfx ++ q))) →
      buildDeadFields deadVal pfx sfs = vfs
    | [], [], _, _, _, _, _ => rfl
    | (sk, sc) :: srest, (_, vc) :: vrest, huniq, hwf, hnl, ⟨hk, hconf, hrest⟩, hmatch => by
        subst hk
        simp only [uniqueKeys, Bool.and_eq_true, Bool.not_eq_true'] at huniq
        simp only [wellFormedFields, Bool.and_eq_true] at hwf
        simp only [hasLiveFields, Bool.or_eq_false_iff] at hnl
        have hhd := buildDeadVal_eq_of_conforms deadVal (pfx ++ [sk]) hwf.1 hnl.1 hconf
          (deadLeaf_match_head deadVal pfx hmatch)
        have htl := buildDeadFields_eq_of_conforms deadVal pfx huniq.2 hwf.2 hnl.2 hrest
          (deadLeaf_match_tail deadVal pfx huniq.1 hmatch)
        simp [buildDeadFields, hhd, htl]
end

mutual
  theorem reconstruct_project_eq {V : Type} (deadVal : FieldPath → V) (pfx : FieldPath) :
      ∀ {s : RecordSchema} {v : RVal V},
      s.wellFormed = true → conforms s v →
      (∀ q, s.isDeadLeaf q = true → v.lookupLeaf q = some (deadVal (pfx ++ q))) →
      reconstructVal deadVal pfx s (projectVal s v) = v
    | .leaf true, .leaf _, _, _, _ => rfl
    | .leaf false, .leaf x, _, _, hmatch => by
        have hm := hmatch [] rfl
        simp only [RVal.lookupLeaf, RVal.lookupPath, List.append_nil, Option.some.injEq] at hm
        simp [reconstructVal, hm]
    | .record _, .record _, hwf, hconf, hmatch => by
        simp only [RecordSchema.wellFormed, Bool.and_eq_true, Bool.not_eq_true'] at hwf
        exact congrArg RVal.record
          (reconstructFields_project_eq deadVal pfx hwf.1.2 hwf.2 hconf hmatch)

  theorem reconstructFields_project_eq {V : Type} (deadVal : FieldPath → V) (pfx : FieldPath) :
      ∀ {sfs : List (String × RecordSchema)} {vfs : List (String × RVal V)},
      uniqueKeys sfs = true → wellFormedFields sfs = true →
      conformsFields sfs vfs →
      (∀ q, (RecordSchema.record sfs).isDeadLeaf q = true →
        (RVal.record vfs).lookupLeaf q = some (deadVal (pfx ++ q))) →
      reconstructFields deadVal pfx sfs (projectFields sfs vfs) = vfs
    | [], [], _, _, _, _ => rfl
    | (sk, sc) :: srest, (_, vc) :: vrest, huniq, hwf, ⟨hk, hconf, hrest⟩, hmatch => by
        subst hk
        simp only [uniqueKeys, Bool.and_eq_true, Bool.not_eq_true'] at huniq
        simp only [wellFormedFields, Bool.and_eq_true] at hwf
        have hhd_m := deadLeaf_match_head deadVal pfx hmatch
        have htl := reconstructFields_project_eq deadVal pfx huniq.2 hwf.2 hrest
          (deadLeaf_match_tail deadVal pfx huniq.1 hmatch)
        simp only [projectFields]
        cases hlive : sc.hasLive
        · simp only [Bool.false_eq_true, ↓reduceIte, reconstructFields, hlive]
          rw [buildDeadVal_eq_of_conforms deadVal (pfx ++ [sk]) hwf.1 hlive hconf hhd_m, htl]
        · simp only [↓reduceIte, reconstructFields, hlive]
          rw [reconstruct_project_eq deadVal (pfx ++ [sk]) hwf.1 hconf hhd_m, htl]
end

mutual
  theorem mapRVal_conforms {V : Type} (f : V → V) :
      ∀ {s : RecordSchema} {v : RVal V}, conforms s v → conforms s (mapRVal f v)
    | .leaf _, .leaf _, _ => trivial
    | .record _, .record _, h => mapRValFields_conforms f h

  theorem mapRValFields_conforms {V : Type} (f : V → V) :
      ∀ {sfs : List (String × RecordSchema)} {vfs : List (String × RVal V)},
      conformsFields sfs vfs → conformsFields sfs (mapRValFields f vfs)
    | [], [], _ => trivial
    | (_, _) :: _, (_, _) :: _, ⟨hk, hc, hrest⟩ =>
        ⟨hk, mapRVal_conforms f hc, mapRValFields_conforms f hrest⟩
end

mutual
  theorem projectVal_mapRVal {V : Type} (f : V → V) :
      ∀ (s : RecordSchema) (v : RVal V),
      projectVal s (mapRVal f v) = mapRVal f (projectVal s v)
    | .leaf _, _ => rfl
    | .record _, .leaf _ => rfl
    | .record sfs, .record vfs => congrArg RVal.record (projectFields_mapRVal f sfs vfs)

  theorem projectFields_mapRVal {V : Type} (f : V → V) :
      ∀ (sfs : List (String × RecordSchema)) (vfs : List (String × RVal V)),
      projectFields sfs (mapRValFields f vfs) = mapRValFields f (projectFields sfs vfs)
    | [], _ => rfl
    | _ :: _, [] => rfl
    | (_, sc) :: srest, (_, vc) :: vrest => by
        simp only [mapRValFields, projectFields]
        cases sc.hasLive
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact projectFields_mapRVal f srest vrest
        · simp only [↓reduceIte, mapRValFields]
          rw [projectVal_mapRVal f sc vc, projectFields_mapRVal f srest vrest]
end

/- Kernel-decidable completeness check that every dead leaf in `s` maps via
   `deadSlot r p = some idx` with `slotOrigin idx = .inr (r, p)`. -/
mutual
  def allDeadMapped {PartialCount HiddenCount WholeHidden : Nat}
      (r : Fin PartialCount)
      (deadSlot : Fin PartialCount → FieldPath → Option (Fin HiddenCount))
      (slotOrigin : Fin HiddenCount → Sum (Fin WholeHidden) (Fin PartialCount × FieldPath))
      (pfx : FieldPath) : RecordSchema → Bool
    | .leaf true => true
    | .leaf false =>
        match deadSlot r pfx with
        | some idx => decide (slotOrigin idx = .inr (r, pfx))
        | none => false
    | .record fs => allDeadMappedFields r deadSlot slotOrigin pfx fs

  def allDeadMappedFields {PartialCount HiddenCount WholeHidden : Nat}
      (r : Fin PartialCount)
      (deadSlot : Fin PartialCount → FieldPath → Option (Fin HiddenCount))
      (slotOrigin : Fin HiddenCount → Sum (Fin WholeHidden) (Fin PartialCount × FieldPath))
      (pfx : FieldPath) : List (String × RecordSchema) → Bool
    | [] => true
    | (k, c) :: rest =>
        allDeadMapped r deadSlot slotOrigin (pfx ++ [k]) c &&
        allDeadMappedFields r deadSlot slotOrigin pfx rest
end

/- Kernel-decidable completeness check that every live leaf in `s` maps via
   `liveSlot r p = some idx` with `liveOrigin idx = (r, p)`. -/
mutual
  def allLiveMapped {PartialCount LiveLeafCount : Nat}
      (r : Fin PartialCount)
      (liveSlot : Fin PartialCount → FieldPath → Option (Fin LiveLeafCount))
      (liveOrigin : Fin LiveLeafCount → Fin PartialCount × FieldPath)
      (pfx : FieldPath) : RecordSchema → Bool
    | .leaf false => true
    | .leaf true =>
        match liveSlot r pfx with
        | some idx => decide (liveOrigin idx = (r, pfx))
        | none => false
    | .record fs => allLiveMappedFields r liveSlot liveOrigin pfx fs

  def allLiveMappedFields {PartialCount LiveLeafCount : Nat}
      (r : Fin PartialCount)
      (liveSlot : Fin PartialCount → FieldPath → Option (Fin LiveLeafCount))
      (liveOrigin : Fin LiveLeafCount → Fin PartialCount × FieldPath)
      (pfx : FieldPath) : List (String × RecordSchema) → Bool
    | [] => true
    | (k, c) :: rest =>
        allLiveMapped r liveSlot liveOrigin (pfx ++ [k]) c &&
        allLiveMappedFields r liveSlot liveOrigin pfx rest
end

theorem allDeadMapped_lookup {PartialCount HiddenCount WholeHidden : Nat}
    (r : Fin PartialCount)
    (deadSlot : Fin PartialCount → FieldPath → Option (Fin HiddenCount))
    (slotOrigin : Fin HiddenCount → Sum (Fin WholeHidden) (Fin PartialCount × FieldPath)) :
    ∀ (p pfx : FieldPath) {s : RecordSchema},
    allDeadMapped r deadSlot slotOrigin pfx s = true →
    s.isDeadLeaf p = true →
    ∃ idx, deadSlot r (pfx ++ p) = some idx ∧ slotOrigin idx = .inr (r, pfx ++ p)
  | [], pfx, .leaf false, hmap, _ => by
      simp only [allDeadMapped, List.append_nil] at hmap ⊢
      cases hds : deadSlot r pfx with
      | none => rw [hds] at hmap; cases hmap
      | some idx =>
          rw [hds] at hmap
          exact ⟨idx, rfl, of_decide_eq_true hmap⟩
  | [], _, .leaf true, _, hdead => by cases hdead
  | [], _, .record _, _, hdead => by cases hdead
  | k :: rest, pfx, .record sfs, hmap, hdead => by
      rw [isDeadLeaf_iff] at hdead
      simp only [RecordSchema.lookupPath] at hdead
      cases hlu : assocLookup sfs k with
      | none => rw [hlu] at hdead; cases hdead
      | some sc =>
          rw [hlu] at hdead
          have hsub := lookup_allDeadMappedFields r deadSlot slotOrigin pfx hmap hlu
          have hsd : sc.isDeadLeaf rest = true := (isDeadLeaf_iff sc rest).mpr hdead
          obtain ⟨idx, h1, h2⟩ := allDeadMapped_lookup r deadSlot slotOrigin rest (pfx ++ [k]) hsub hsd
          simpa [List.append_assoc] using (⟨idx, h1, h2⟩ : ∃ idx, deadSlot r ((pfx ++ [k]) ++ rest) = some idx ∧ slotOrigin idx = .inr (r, (pfx ++ [k]) ++ rest))
  | _ :: _, _, .leaf _, _, hdead => by cases hdead
where
  lookup_allDeadMappedFields (r : Fin PartialCount)
      (deadSlot : Fin PartialCount → FieldPath → Option (Fin HiddenCount))
      (slotOrigin : Fin HiddenCount → Sum (Fin WholeHidden) (Fin PartialCount × FieldPath))
      (pfx : FieldPath) :
      ∀ {sfs : List (String × RecordSchema)} {k : String} {sc : RecordSchema},
      allDeadMappedFields r deadSlot slotOrigin pfx sfs = true →
      assocLookup sfs k = some sc →
      allDeadMapped r deadSlot slotOrigin (pfx ++ [k]) sc = true
    | (_, _) :: _, _, _, hmap, hlu => by
        simp only [allDeadMappedFields, Bool.and_eq_true] at hmap
        simp only [assocLookup] at hlu
        split at hlu
        · rename_i heq; subst heq; cases hlu; exact hmap.1
        · exact lookup_allDeadMappedFields r deadSlot slotOrigin pfx hmap.2 hlu

/-- Concrete state with non-partial retained coordinates `core`, full nested
    record variables `recs`, and whole-omitted hidden variables `wholeHidden`. -/
structure RawState (C V : Type) (PartialCount WholeHidden : Nat) where
  core : C
  recs : Fin PartialCount → RVal V
  wholeHidden : Fin WholeHidden → V

/-- Reduced (projected visited-state key) state with `core` and pruned nested
    record projections `projRecs`. -/
structure KeyState (C V : Type) (PartialCount : Nat) where
  core : C
  projRecs : Fin PartialCount → RVal V

/-- Kernel-decidable consistency check for each hidden slot origin entry. -/
def slotOriginOk {PC WH HC : Nat}
    (partialSchema : Fin PC → RecordSchema)
    (slotOrigin : Fin HC → Sum (Fin WH) (Fin PC × FieldPath))
    (wholeSlot : Fin WH → Fin HC)
    (deadSlot : Fin PC → FieldPath → Option (Fin HC))
    (i : Fin HC) : Bool :=
  match slotOrigin i with
  | .inl w => decide (wholeSlot w = i)
  | .inr (r, p) => (partialSchema r).isDeadLeaf p && decide (deadSlot r p = some i)

/-- One totality-validated shadowed or conditional expression obligation bound to
    its source branch index, branch guard ID, and lowered expression term ID. -/
structure ShadowedObl where
  branch : Nat
  guardId : Nat
  termId : Nat
  deriving DecidableEq, Repr

/-- Kernel-decidable check that a branch consumes the exact validated shadowed
    obligations recorded for `(branch, guardId)`. -/
def shadowedBranchOk (branch guardId : Nat)
    (branchObls validated : List ShadowedObl) : Bool :=
  decide (branchObls = validated.filter (fun o => o.branch == branch)) &&
  branchObls.all (fun o => o.branch == branch && o.guardId == guardId)

/-- Evaluate one shadowed obligation only when `(branch, guardId)` matches and
    the obligation appears in the validated lowering table; any missing,
    foreign-guard, or unvalidated obligation evaluates to `none`. -/
def evalValidatedShadowed {V : Type} (branch guardId : Nat)
    (validated : List ShadowedObl) (eval : Nat → Nat → V) (o : ShadowedObl) : Option V :=
  if o.branch == branch && o.guardId == guardId && validated.contains o then
    some (eval o.guardId o.termId)
  else
    none

private theorem allDefined_map_of_forall {α β : Type} {f : α → Option β} :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).isSome = true) → allDefined (xs.map f)
  | [], _ => trivial
  | x :: xs, hall => by
      have hx := hall x (by simp)
      simp only [List.map]
      cases hfx : f x with
      | none => rw [hfx] at hx; cases hx
      | some _ =>
          exact allDefined_map_of_forall xs (fun y hy => hall y (by simp [hy]))

theorem evalValidatedShadowed_allDefined {V : Type} (branch guardId : Nat)
    (branchObls validated : List ShadowedObl) (eval : Nat → Nat → V)
    (hok : shadowedBranchOk branch guardId branchObls validated = true) :
    allDefined (branchObls.map (evalValidatedShadowed branch guardId validated eval)) := by
  simp only [shadowedBranchOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨hfilt, hall⟩
  apply allDefined_map_of_forall
  intro o ho
  have hbg := hall o ho
  have hmem : o ∈ validated := by
    rw [hfilt] at ho
    exact (List.mem_filter.mp ho).1
  have hcont : validated.contains o = true := List.contains_iff_mem.mpr hmem
  simp only [evalValidatedShadowed, hbg, hcont, Bool.and_self, ↓reduceIte, Option.isSome_some]

/-- Connected erasure model over inductive nested fixed-schema records with
    explicit live-sibling reading, path reconstruction, `DOMAIN` stability,
    and validated guarded shadowed-term definedness. -/
structure RecordModel (C V W : Type) (PartialCount WholeHidden LiveLeafCount HiddenCount : Nat) where
  defaultVal : V
  partialSchema : Fin PartialCount → RecordSchema
  liveOrigin : Fin LiveLeafCount → Fin PartialCount × FieldPath
  liveSlot : Fin PartialCount → FieldPath → Option (Fin LiveLeafCount)
  slotOrigin : Fin HiddenCount → Sum (Fin WholeHidden) (Fin PartialCount × FieldPath)
  wholeSlot : Fin WholeHidden → Fin HiddenCount
  deadSlot : Fin PartialCount → FieldPath → Option (Fin HiddenCount)
  schemaWellFormed : ∀ r : Fin PartialCount,
    (partialSchema r).wellFormed = true ∧ (partialSchema r).hasLive = true ∧ (partialSchema r).hasDead = true
  liveOriginValid : ∀ i : Fin LiveLeafCount,
    (partialSchema (liveOrigin i).1).isLiveLeaf (liveOrigin i).2 = true ∧
    liveSlot (liveOrigin i).1 (liveOrigin i).2 = some i
  liveSlotComplete : ∀ r : Fin PartialCount,
    allLiveMapped r liveSlot liveOrigin [] (partialSchema r) = true
  slotOriginValid : ∀ i : Fin HiddenCount,
    slotOriginOk partialSchema slotOrigin wholeSlot deadSlot i = true
  wholeSlotValid : ∀ w : Fin WholeHidden, slotOrigin (wholeSlot w) = .inl w
  deadSlotComplete : ∀ r : Fin PartialCount,
    allDeadMapped r deadSlot slotOrigin [] (partialSchema r) = true
  initial : KeyState C V PartialCount → (Fin LiveLeafCount → Option V) → W → Prop
  seed : KeyState C V PartialCount → (Fin LiveLeafCount → Option V) → W → (Fin HiddenCount → V)
  step : KeyState C V PartialCount → KeyState C V PartialCount →
    (Fin LiveLeafCount → Option V) → (Fin LiveLeafCount → Option V) → W → Prop
  update : KeyState C V PartialCount → KeyState C V PartialCount →
    (Fin LiveLeafCount → Option V) → (Fin LiveLeafCount → Option V) → W →
    (Fin HiddenCount → V) → (Fin HiddenCount → V)
  validatedInitShadowed : List ShadowedObl
  validatedStepShadowed : List ShadowedObl
  initBranchId : W → Nat
  initBranchGuard : W → Nat
  initBranchObls : W → List ShadowedObl
  stepBranchId : W → Nat
  stepBranchGuard : W → Nat
  stepBranchObls : W → List ShadowedObl
  initShadowedEval : KeyState C V PartialCount → (Fin LiveLeafCount → Option V) → W → Nat → Nat → V
  stepShadowedEval : KeyState C V PartialCount → KeyState C V PartialCount →
    (Fin LiveLeafCount → Option V) → (Fin LiveLeafCount → Option V) → W →
    (Fin HiddenCount → V) → Nat → Nat → V
  initShadowedOk : ∀ k lv w, initial k lv w →
    shadowedBranchOk (initBranchId w) (initBranchGuard w) (initBranchObls w) validatedInitShadowed = true
  stepShadowedOk : ∀ k l lvk lvl w, step k l lvk lvl w →
    shadowedBranchOk (stepBranchId w) (stepBranchGuard w) (stepBranchObls w) validatedStepShadowed = true
  observe : KeyState C V PartialCount → (Fin LiveLeafCount → Option V) → Prop
  initObserve : KeyState C V PartialCount → (Fin LiveLeafCount → Option V) → Prop := fun _ _ => True
  constraint : KeyState C V PartialCount → (Fin LiveLeafCount → Option V) → Prop := fun _ _ => True
  actionConstraint : KeyState C V PartialCount → KeyState C V PartialCount →
    (Fin LiveLeafCount → Option V) → (Fin LiveLeafCount → Option V) → Prop := fun _ _ _ _ => True
  actionObserve : KeyState C V PartialCount → KeyState C V PartialCount →
    (Fin LiveLeafCount → Option V) → (Fin LiveLeafCount → Option V) → Prop := fun _ _ _ _ => True

namespace RecordModel
variable {C V W : Type} {PC WH LL HC : Nat} (m : RecordModel C V W PC WH LL HC)

def schemaValid (s : RawState C V PC WH) : Prop :=
  ∀ r : Fin PC, conforms (m.partialSchema r) (s.recs r)

def keyValid (k : KeyState C V PC) : Prop :=
  ∀ r : Fin PC, conforms (m.partialSchema r).projected (k.projRecs r)

abbrev ValidState := { s : RawState C V PC WH // m.schemaValid s }

def projectRaw (s : RawState C V PC WH) : KeyState C V PC :=
  ⟨s.core, fun r => projectVal (m.partialSchema r) (s.recs r)⟩

def project (s : m.ValidState) : KeyState C V PC :=
  m.projectRaw s.val

def readLive (recs : Fin PC → RVal V) : Fin LL → Option V :=
  fun i => (recs (m.liveOrigin i).1).lookupLeaf (m.liveOrigin i).2

def extractHidden (s : RawState C V PC WH) : Fin HC → V :=
  fun i =>
    match m.slotOrigin i with
    | .inl w => s.wholeHidden w
    | .inr (r, p) => ((s.recs r).lookupLeaf p).getD m.defaultVal

def reconstructRecs (projRecs : Fin PC → RVal V) (h : Fin HC → V) : Fin PC → RVal V :=
  fun r =>
    reconstructVal
      (fun p => match m.deadSlot r p with | some i => h i | none => m.defaultVal)
      [] (m.partialSchema r) (projRecs r)

def mkRaw (k : KeyState C V PC) (h : Fin HC → V) : RawState C V PC WH :=
  ⟨k.core, m.reconstructRecs k.projRecs h, fun w => h (m.wholeSlot w)⟩

theorem keyValid_projectRaw {s : RawState C V PC WH} (hs : m.schemaValid s) :
    m.keyValid (m.projectRaw s) :=
  fun r => projectVal_conforms (hs r)

theorem schemaValid_mkRaw {k : KeyState C V PC} (hk : m.keyValid k) (h : Fin HC → V) :
    m.schemaValid (m.mkRaw k h) :=
  fun r => reconstructVal_conforms _ [] (hk r)

theorem project_reconstruct {k : KeyState C V PC} (hk : m.keyValid k) (h : Fin HC → V) :
    m.projectRaw (m.mkRaw k h) = k := by
  cases k with
  | mk core projRecs =>
      simp only [projectRaw, mkRaw, reconstructRecs]
      congr 1
      funext r
      exact ErasureRule.project_reconstruct _ [] (m.schemaWellFormed r).2.1 (hk r)

theorem live_sibling_reads_original (s : m.ValidState) :
    m.readLive (m.project s).projRecs = m.readLive s.val.recs := by
  funext i
  exact lookupLeaf_project_live (m.liveOrigin i).2 (s.property (m.liveOrigin i).1) (m.liveOriginValid i).1

theorem domain_preserved (s : m.ValidState) (r : Fin PC) (p : FieldPath) :
    (s.val.recs r).domAt p = (m.partialSchema r).keysAt p :=
  domAt_eq_schemaKeys (s.property r) p

theorem reconstruct_project_valid (s : m.ValidState) :
    m.reconstructRecs (m.project s).projRecs (m.extractHidden s.val) = s.val.recs := by
  funext r
  apply reconstruct_project_eq _ [] (m.schemaWellFormed r).1 (s.property r)
  intro q hq
  obtain ⟨idx, hds, horig⟩ := allDeadMapped_lookup r m.deadSlot m.slotOrigin q [] (m.deadSlotComplete r) hq
  simp only [List.nil_append] at hds horig ⊢
  rw [hds]
  simp only [extractHidden, horig]
  have hlu : (m.partialSchema r).lookupPath q = some (.leaf false) := (isDeadLeaf_iff _ _).mp hq
  obtain ⟨x, hx⟩ := lookupLeaf_some_of_conforms q (s.property r) hlu
  simp [hx]

theorem extract_reconstruct {k : KeyState C V PC} (hk : m.keyValid k) (h : Fin HC → V) :
    m.extractHidden (m.mkRaw k h) = h := by
  funext i
  simp only [extractHidden, mkRaw, reconstructRecs]
  have hsv := m.slotOriginValid i
  simp only [slotOriginOk] at hsv
  cases horig : m.slotOrigin i with
  | inl w =>
      rw [horig] at hsv
      have hw : m.wholeSlot w = i := of_decide_eq_true hsv
      simp [hw]
  | inr rp =>
      rcases rp with ⟨r, p⟩
      rw [horig] at hsv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsv
      have hlu := lookupLeaf_reconstruct_dead
        (fun q => match m.deadSlot r q with | some j => h j | none => m.defaultVal)
        p [] (hk r) hsv.1
      simp only [List.nil_append, hsv.2] at hlu
      simp [hlu]

def initShadowed (k : KeyState C V PC) (lv : Fin LL → Option V) (w : W) : List (Option V) :=
  (m.initBranchObls w).map
    (evalValidatedShadowed (m.initBranchId w) (m.initBranchGuard w) m.validatedInitShadowed (m.initShadowedEval k lv w))

def stepShadowed (k l : KeyState C V PC) (lvk lvl : Fin LL → Option V) (w : W) (h : Fin HC → V) : List (Option V) :=
  (m.stepBranchObls w).map
    (evalValidatedShadowed (m.stepBranchId w) (m.stepBranchGuard w) m.validatedStepShadowed (m.stepShadowedEval k l lvk lvl w h))

theorem initShadowedValid (k : KeyState C V PC) (lv : Fin LL → Option V) (w : W)
    (hi : m.initial k lv w) : allDefined (m.initShadowed k lv w) :=
  evalValidatedShadowed_allDefined _ _ _ _ _ (m.initShadowedOk k lv w hi)

theorem stepShadowedValid (k l : KeyState C V PC) (lvk lvl : Fin LL → Option V) (w : W) (h : Fin HC → V)
    (hs : m.step k l lvk lvl w) : allDefined (m.stepShadowed k l lvk lvl w h) :=
  evalValidatedShadowed_allDefined _ _ _ _ _ (m.stepShadowedOk k l lvk lvl w hs)

def rawConcrete : System (RawState C V PC WH) where
  initial s :=
    ∃ w, m.keyValid (m.projectRaw s) ∧
         m.initial (m.projectRaw s) (m.readLive s.recs) w ∧
         allDefined (m.initShadowed (m.projectRaw s) (m.readLive s.recs) w) ∧
         s = m.mkRaw (m.projectRaw s) (m.seed (m.projectRaw s) (m.readLive s.recs) w)
  next s t :=
    ∃ w, m.keyValid (m.projectRaw s) ∧ m.keyValid (m.projectRaw t) ∧
         m.step (m.projectRaw s) (m.projectRaw t) (m.readLive s.recs) (m.readLive t.recs) w ∧
         allDefined (m.stepShadowed (m.projectRaw s) (m.projectRaw t) (m.readLive s.recs) (m.readLive t.recs) w (m.extractHidden s)) ∧
         t = m.mkRaw (m.projectRaw t) (m.update (m.projectRaw s) (m.projectRaw t) (m.readLive s.recs) (m.readLive t.recs) w (m.extractHidden s))
  safe s := m.observe (m.projectRaw s) (m.readLive s.recs)

/-- Inductive schema conformance: every reachable concrete state conforms to
    `m.partialSchema` at every partially-erased nested record variable. -/
theorem schema_invariant {s : RawState C V PC WH} (hr : Reachable m.rawConcrete s) :
    m.schemaValid s := by
  induction hr with
  | initial hi =>
      rcases hi with ⟨_, hkv, _, _, hEq⟩
      rw [hEq]
      exact m.schemaValid_mkRaw hkv _
  | step _ hn _ =>
      rcases hn with ⟨_, _, hkv, _, _, hEq⟩
      rw [hEq]
      exact m.schemaValid_mkRaw hkv _

def concrete : System m.ValidState where
  initial s := m.rawConcrete.initial s.val
  next s t := m.rawConcrete.next s.val t.val
  safe s := m.rawConcrete.safe s.val

def reduced : System (KeyState C V PC) where
  initial k := ∃ w, m.keyValid k ∧ m.initial k (m.readLive k.projRecs) w
  next k l := ∃ w, m.keyValid k ∧ m.keyValid l ∧ m.step k l (m.readLive k.projRecs) (m.readLive l.projRecs) w
  safe k := m.observe k (m.readLive k.projRecs)

theorem shadowed_init_defined (s : m.ValidState) (w : W)
    (hi : m.initial (m.project s) (m.readLive s.val.recs) w) :
    allDefined (m.initShadowed (m.project s) (m.readLive s.val.recs) w) :=
  m.initShadowedValid (m.project s) (m.readLive s.val.recs) w hi

theorem shadowed_step_defined (s t : m.ValidState) (w : W)
    (hs : m.step (m.project s) (m.project t) (m.readLive s.val.recs) (m.readLive t.val.recs) w) :
    allDefined (m.stepShadowed (m.project s) (m.project t) (m.readLive s.val.recs) (m.readLive t.val.recs) w (m.extractHidden s.val)) :=
  m.stepShadowedValid (m.project s) (m.project t) (m.readLive s.val.recs) (m.readLive t.val.recs) w (m.extractHidden s.val) hs

theorem certificate : Certificate m.concrete m.reduced m.project := by
  constructor
  · intro k
    constructor
    · rintro ⟨w, hkv, hi⟩
      let h := m.seed k (m.readLive k.projRecs) w
      let sRaw := m.mkRaw k h
      have hsVal : m.schemaValid sRaw := m.schemaValid_mkRaw hkv h
      let s : m.ValidState := ⟨sRaw, hsVal⟩
      have hproj : m.project s = k := m.project_reconstruct hkv h
      have hprojRaw : m.projectRaw s.val = k := hproj
      have hlive : m.readLive s.val.recs = m.readLive k.projRecs := by
        rw [← m.live_sibling_reads_original s, hproj]
      refine ⟨s, ⟨w, ?_, ?_, ?_, ?_⟩, hproj⟩
      · rw [hprojRaw]; exact hkv
      · rw [hprojRaw, hlive]; exact hi
      · rw [hprojRaw, hlive]; exact m.initShadowedValid k (m.readLive k.projRecs) w hi
      · rw [hprojRaw, hlive]
    · rintro ⟨s, ⟨w, hkv, hi, _, _⟩, rfl⟩
      rw [← m.live_sibling_reads_original s] at hi
      exact ⟨w, hkv, hi⟩
  · intro s l
    constructor
    · rintro ⟨w, hkvs, hkvl, hst⟩
      let h' := m.update (m.project s) l (m.readLive (m.project s).projRecs) (m.readLive l.projRecs) w (m.extractHidden s.val)
      let tRaw := m.mkRaw l h'
      have htVal : m.schemaValid tRaw := m.schemaValid_mkRaw hkvl h'
      let t : m.ValidState := ⟨tRaw, htVal⟩
      have hproj : m.project t = l := m.project_reconstruct hkvl h'
      have hprojRaw : m.projectRaw t.val = l := hproj
      have hlives : m.readLive s.val.recs = m.readLive (m.project s).projRecs :=
        (m.live_sibling_reads_original s).symm
      have hlivet : m.readLive t.val.recs = m.readLive l.projRecs := by
        rw [← m.live_sibling_reads_original t, hproj]
      refine ⟨t, ⟨w, hkvs, ?_, ?_, ?_, ?_⟩, hproj⟩
      · rw [hprojRaw]; exact hkvl
      · rw [hprojRaw, hlives, hlivet]; exact hst
      · rw [hprojRaw, hlives, hlivet]
        exact m.stepShadowedValid (m.project s) l (m.readLive (m.project s).projRecs) (m.readLive l.projRecs) w (m.extractHidden s.val) hst
      · rw [hprojRaw, hlives, hlivet]; rfl
    · rintro ⟨t, ⟨w, hkvs, hkvl, hst, _, _⟩, rfl⟩
      rw [← m.live_sibling_reads_original s, ← m.live_sibling_reads_original t] at hst
      exact ⟨w, hkvs, hkvl, hst⟩
  · intro s
    change m.observe (m.project s) (m.readLive s.val.recs) ↔ m.observe (m.project s) (m.readLive (m.project s).projRecs)
    rw [m.live_sibling_reads_original s]

theorem reachable_raw_of_valid {s : m.ValidState} (hr : Reachable m.concrete s) :
    Reachable m.rawConcrete s.val := by
  induction hr with
  | initial hi => exact .initial hi
  | step _ hn ih => exact .step ih hn

theorem reachable_valid_of_raw {s : RawState C V PC WH} (hr : Reachable m.rawConcrete s) :
    Reachable m.concrete ⟨s, m.schema_invariant hr⟩ := by
  induction hr with
  | initial hi => exact .initial hi
  | step _ hn ih => exact .step ih hn

theorem optimization_correct :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ a, Reachable m.reduced a → m.reduced.safe a) := safety_iff m.certificate

theorem raw_optimization_correct :
    (∀ s, Reachable m.rawConcrete s → m.rawConcrete.safe s) ↔
    (∀ a, Reachable m.reduced a → m.reduced.safe a) := by
  rw [← m.optimization_correct]
  constructor
  · intro h s hs
    exact h s.val (m.reachable_raw_of_valid hs)
  · intro h s hs
    exact h ⟨s, m.schema_invariant hs⟩ (m.reachable_valid_of_raw hs)

theorem specification_correct :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ a, Reachable (withStuttering m.reduced) a → m.reduced.safe a) := by
  simpa only [stuttering_reachable_iff] using m.optimization_correct

theorem counterexample_lifts {a} (ha : Reachable m.reduced a) (bad : ¬ m.reduced.safe a) :
    ∃ s, Reachable m.concrete s ∧ m.project s = a ∧ ¬ m.concrete.safe s := by
  obtain ⟨s, hs, he⟩ := reachable_backward m.certificate ha
  refine ⟨s, hs, he, ?_⟩
  intro good
  apply bad
  rw [← he]
  exact (m.certificate.observe s).mp good

theorem deadlock_preserved (s : m.ValidState) :
    (¬ ∃ t, m.concrete.next s t) ↔ (¬ ∃ a, m.reduced.next (m.project s) a) := by
  constructor
  · intro noStep ⟨a, ha⟩
    obtain ⟨t, ht, _⟩ := (m.certificate.next s a).mp ha
    exact noStep ⟨t, ht⟩
  · intro noStep ⟨t, ht⟩
    exact noStep ⟨m.project t, (m.certificate.next s (m.project t)).mpr ⟨t, ht, rfl⟩⟩

def constrainedConcrete : ConstrainedSystem m.ValidState where
  toSystem := m.concrete
  initSafe s := m.initObserve (m.project s) (m.readLive s.val.recs)
  constraint s := m.constraint (m.project s) (m.readLive s.val.recs)
  actionConstraint s t := m.actionConstraint (m.project s) (m.project t) (m.readLive s.val.recs) (m.readLive t.val.recs)
  actionSafe s t := m.actionObserve (m.project s) (m.project t) (m.readLive s.val.recs) (m.readLive t.val.recs)

def constrainedReduced : ConstrainedSystem (KeyState C V PC) where
  toSystem := m.reduced
  initSafe k := m.initObserve k (m.readLive k.projRecs)
  constraint k := m.constraint k (m.readLive k.projRecs)
  actionConstraint k l := m.actionConstraint k l (m.readLive k.projRecs) (m.readLive l.projRecs)
  actionSafe k l := m.actionObserve k l (m.readLive k.projRecs) (m.readLive l.projRecs)

theorem constrained_certificate :
    ConstrainedCertificate m.constrainedConcrete m.constrainedReduced m.project :=
  constrainedOfProjectedAction m.certificate
    (fun s => by
      change m.initObserve (m.project s) (m.readLive s.val.recs) ↔ m.initObserve (m.project s) (m.readLive (m.project s).projRecs)
      rw [m.live_sibling_reads_original s])
    (fun s => by
      change m.constraint (m.project s) (m.readLive s.val.recs) ↔ m.constraint (m.project s) (m.readLive (m.project s).projRecs)
      rw [m.live_sibling_reads_original s])
    (fun s t => by
      change m.actionConstraint (m.project s) (m.project t) (m.readLive s.val.recs) (m.readLive t.val.recs) ↔
        m.actionConstraint (m.project s) (m.project t) (m.readLive (m.project s).projRecs) (m.readLive (m.project t).projRecs)
      rw [m.live_sibling_reads_original s, m.live_sibling_reads_original t])
    (fun s t => by
      change m.actionObserve (m.project s) (m.project t) (m.readLive s.val.recs) (m.readLive t.val.recs) ↔
        m.actionObserve (m.project s) (m.project t) (m.readLive (m.project s).projRecs) (m.readLive (m.project t).projRecs)
      rw [m.live_sibling_reads_original s, m.live_sibling_reads_original t])

/-! ### Equivariance for leaf-value symmetry actions preserving record field names -/

def actKey {G : Type} (actC : G → C → C) (actV : G → V → V)
    (g : G) (k : KeyState C V PC) : KeyState C V PC :=
  ⟨actC g k.core, fun r => mapRVal (actV g) (k.projRecs r)⟩

def actRaw {G : Type} (actC : G → C → C) (actV : G → V → V)
    (g : G) (s : RawState C V PC WH) : RawState C V PC WH :=
  ⟨actC g s.core, fun r => mapRVal (actV g) (s.recs r), fun w => actV g (s.wholeHidden w)⟩

def actValid {G : Type} (actC : G → C → C) (actV : G → V → V)
    (g : G) (s : m.ValidState) : m.ValidState :=
  ⟨actRaw actC actV g s.val, fun r => mapRVal_conforms (actV g) (s.property r)⟩

theorem project_equivariant {G : Type} (actC : G → C → C) (actV : G → V → V)
    (g : G) (s : m.ValidState) :
    m.project (m.actValid actC actV g s) = actKey actC actV g (m.project s) := by
  simp only [project, projectRaw, actValid, actRaw, actKey]
  congr 1
  funext r
  exact projectVal_mapRVal (actV g) (m.partialSchema r) (s.val.recs r)

theorem reduced_automorphism_of_concrete {G : Type} (actC : G → C → C) (actV : G → V → V)
    (g : G)
    (hInit : ∀ s : m.ValidState, m.concrete.initial s → m.concrete.initial (m.actValid actC actV g s))
    (hNext : ∀ s t : m.ValidState, m.concrete.next s t →
      m.concrete.next (m.actValid actC actV g s) (m.actValid actC actV g t))
    (hSafe : ∀ s : m.ValidState, m.concrete.safe (m.actValid actC actV g s) ↔ m.concrete.safe s) :
    (∀ k, m.reduced.initial k → m.reduced.initial (actKey actC actV g k)) ∧
    (∀ k l, m.reduced.next k l → m.reduced.next (actKey actC actV g k) (actKey actC actV g l)) ∧
    (∀ k, m.keyValid k → (m.reduced.safe (actKey actC actV g k) ↔ m.reduced.safe k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨s, hs, rfl⟩ := (m.certificate.initial k).mp hk
    have hact := hInit s hs
    have hred := (m.certificate.initial (m.project (m.actValid actC actV g s))).mpr ⟨_, hact, rfl⟩
    rwa [m.project_equivariant actC actV g s] at hred
  · intro k l hkl
    have hkv : m.keyValid k := by rcases hkl with ⟨_, hkv, _⟩; exact hkv
    let s : m.ValidState := ⟨m.mkRaw k (fun _ => m.defaultVal), m.schemaValid_mkRaw hkv _⟩
    have hps : m.project s = k := m.project_reconstruct hkv _
    have hkl' : m.reduced.next (m.project s) l := hps.symm ▸ hkl
    obtain ⟨t, ht, rfl⟩ := (m.certificate.next s l).mp hkl'
    have hact := hNext s t ht
    have hred := (m.certificate.next (m.actValid actC actV g s) (m.project (m.actValid actC actV g t))).mpr ⟨_, hact, rfl⟩
    rwa [m.project_equivariant actC actV g s, m.project_equivariant actC actV g t, hps] at hred
  · intro k hkv
    let s : m.ValidState := ⟨m.mkRaw k (fun _ => m.defaultVal), m.schemaValid_mkRaw hkv _⟩
    have hps : m.project s = k := m.project_reconstruct hkv _
    have h1 := (m.certificate.observe (m.actValid actC actV g s)).symm
    have h2 := hSafe s
    have h3 := m.certificate.observe s
    rw [m.project_equivariant actC actV g s, hps] at h1
    rw [hps] at h3
    exact h1.trans (h2.trans h3)

end RecordModel
end TlxOptimization.ErasureRule

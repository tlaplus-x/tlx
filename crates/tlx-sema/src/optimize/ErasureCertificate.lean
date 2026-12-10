/- Connected deletion of unobserved state. The emitted transfers are total:
   literals, old-state copies and frames. Retained transitions and observations
   cannot inspect hidden state. No preservation obligations are premises. -/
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

def orbitSetoid (_m : Model C H W) {G : Type} (actC : G → C → C) (e : G) (mul : G → G → G) (inv : G → G)
    (hId : ∀ c, actC e c = c)
    (hMul : ∀ g₁ g₂ c, actC (mul g₁ g₂) c = actC g₂ (actC g₁ c))
    (hInv : ∀ g c, actC (inv g) (actC g c) = c) : Setoid C where
  r a b := ∃ g, actC g a = b
  iseqv := {
    refl := fun c => ⟨e, hId c⟩
    symm := by rintro a b ⟨g, rfl⟩; exact ⟨inv g, hInv g a⟩
    trans := by rintro a b c ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨mul g₁ g₂, hMul g₁ g₂ a⟩
  }

theorem compose_orbit_quotient {G : Type} (actC : G → C → C) (actH : G → H → H)
    (e : G) (mul : G → G → G) (inv : G → G) (h0 : H)
    (hId : ∀ c, actC e c = c)
    (hMul : ∀ g₁ g₂ c, actC (mul g₁ g₂) c = actC g₂ (actC g₁ c))
    (hInv : ∀ g c, actC (inv g) (actC g c) = c)
    (hInit : ∀ g s, m.concrete.initial s → m.concrete.initial (actC g s.1, actH g s.2))
    (hNext : ∀ g s t, m.concrete.next s t → m.concrete.next (actC g s.1, actH g s.2) (actC g t.1, actH g t.2))
    (hSafe : ∀ g s, m.concrete.safe (actC g s.1, actH g s.2) ↔ m.concrete.safe s) :
    let st := m.orbitSetoid actC e mul inv hId hMul hInv
    let qProj : C → Quotient st := Quotient.mk st
    let qSys : System (Quotient st) := {
      initial := fun q => ∃ c, m.reduced.initial c ∧ qProj c = q
      next := fun q r => ∃ c d, qProj c = q ∧ m.reduced.next c d ∧ qProj d = r
      safe := fun q => Quotient.liftOn q m.reduced.safe (by
        intro a b hab
        obtain ⟨g, rfl⟩ : ∃ g, actC g a = b := hab
        exact propext ((m.reduced_automorphism_of_concrete actC actH h0 g (hInit g) (hNext g) (hSafe g)).2.2 a).symm)
    }
    Certificate m.concrete qSys (fun s => qProj (m.project s)) := by
  intro st qProj qSys
  have hOrb : Certificate m.reduced qSys qProj := by
    constructor
    · intro q; rfl
    · intro c q
      constructor
      · rintro ⟨x, d, hx, hxd, hd⟩
        obtain ⟨g, hgx⟩ : ∃ g, actC g x = c := Quotient.exact hx
        have hAuto := (m.reduced_automorphism_of_concrete actC actH h0 g (hInit g) (hNext g) (hSafe g)).2.1 x d hxd
        rw [hgx] at hAuto
        have hqd : qProj (actC g d) = qProj d := (Quotient.sound (show st.r d (actC g d) from ⟨g, rfl⟩)).symm
        exact ⟨actC g d, hAuto, hqd.trans hd⟩
      · rintro ⟨d, hcd, hd⟩
        exact ⟨c, d, rfl, hcd, hd⟩
    · intro c; rfl
  exact compose m.certificate hOrb
end Model
end TlxOptimization.ErasureRule

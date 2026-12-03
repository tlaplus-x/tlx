/- Shared orbit-quotient construction for an equivariant `ConstrainedSystem`
under a subgroup of `EquivRule.GroupPerm` (defaulting to the full product
group), proving both plain `Certificate` and `ConstrainedCertificate` on
`Quotient` together with shared safety/liveness/deadlock and composed-quotient
corollaries. -/
set_option autoImplicit false
namespace TlxOptimization.EquivRule
open TlxOptimization
noncomputable section

/-- Extensionality for bijective permutations: equal forward functions determine
equal inverse functions and hence equal `Permutation` values. -/
theorem Permutation.ext {K : Type} {p q : Permutation K} (h : p.toFun = q.toFun) : p = q := by
  cases p with
  | mk tf1 if1 l1 r1 =>
    cases q with
    | mk tf2 if2 l2 r2 =>
      simp only at h
      subst h
      have hinv : if1 = if2 := by
        funext k
        have h1 := l1 (if2 k)
        rw [r2 k] at h1
        exact h1
      subst hinv
      rfl

theorem GroupPerm.ext {d : Nat} {sizes : Fin d → Nat} {p q : GroupPerm sizes}
    (h : ∀ (g : Fin d) (i : Fin (sizes g)), (p g).toFun i = (q g).toFun i) : p = q := by
  funext g
  exact Permutation.ext (funext (h g))

/-- Subgroup of `GroupPerm sizes`, closed under identity, composition, and inverse. -/
structure PermSubgroup {d : Nat} (sizes : Fin d → Nat) where
  mem : GroupPerm sizes → Prop
  mem_identity : mem GroupPerm.identity
  mem_then : ∀ p q, mem p → mem q → mem (p.then q)
  mem_inverse : ∀ p, mem p → mem p.inverse

/-- The full product permutation group (`inGroup := fun _ => True`). -/
def PermSubgroup.full {d : Nat} (sizes : Fin d → Nat) : PermSubgroup sizes where
  mem _ := True
  mem_identity := trivial
  mem_then _ _ _ _ := trivial
  mem_inverse _ _ := trivial

/-- Shared orbit-quotient construction for an equivariant `ConstrainedSystem`
under a `PermSubgroup` of `GroupPerm`, proving both the plain `Certificate`
and `ConstrainedCertificate` on `Quotient`. -/
structure OrbitQuotient {d : Nat} (sizes : Fin d → Nat) (S : Type) where
  subgroup : PermSubgroup sizes := PermSubgroup.full sizes
  system : ConstrainedSystem S
  rename : GroupPerm sizes → S → S
  rename_identity : ∀ s, rename GroupPerm.identity s = s
  rename_then : ∀ p q s, rename (p.then q) s = rename q (rename p s)
  rename_inverse : ∀ p s, rename p.inverse (rename p s) = s
  next_rename : ∀ p, subgroup.mem p → ∀ s t,
    system.toSystem.next s t → system.toSystem.next (rename p s) (rename p t)
  safe_rename : ∀ p, subgroup.mem p → ∀ s,
    system.toSystem.safe (rename p s) ↔ system.toSystem.safe s
  initSafe_rename : ∀ p, subgroup.mem p → ∀ s,
    system.initSafe (rename p s) ↔ system.initSafe s
  constraint_rename : ∀ p, subgroup.mem p → ∀ s,
    system.constraint (rename p s) ↔ system.constraint s
  actionConstraint_rename : ∀ p, subgroup.mem p → ∀ s t,
    system.actionConstraint (rename p s) (rename p t) ↔ system.actionConstraint s t
  actionSafe_rename : ∀ p, subgroup.mem p → ∀ s t,
    system.actionSafe (rename p s) (rename p t) ↔ system.actionSafe s t

theorem certificate_specification_correct {S A : Type} {b : System S} {a : System A} {p : S → A}
    (c : Certificate b a p) :
    (∀ s, Reachable (withStuttering b) s → b.safe s) ↔
    (∀ q, Reachable (withStuttering a) q → a.safe q) := by
  simpa only [stuttering_reachable_iff] using safety_iff c

theorem certificate_counterexample_lifts {S A : Type} {b : System S} {a : System A} {p : S → A}
    (c : Certificate b a p) {q} (hq : Reachable a q) (bad : ¬ a.safe q) :
    ∃ s, Reachable b s ∧ p s = q ∧ ¬ b.safe s := by
  obtain ⟨s, hs, he⟩ := reachable_backward c hq
  refine ⟨s, hs, he, ?_⟩
  intro good
  apply bad
  rw [← he]
  exact (c.observe s).mp good

theorem certificate_deadlock_preserved {S A : Type} {b : System S} {a : System A} {p : S → A}
    (c : Certificate b a p) (s : S) :
    (¬ ∃ t, b.next s t) ↔ (¬ ∃ q, a.next (p s) q) := by
  constructor
  · intro noStep ⟨q, hq⟩
    obtain ⟨t, ht, _⟩ := (c.next s q).mp hq
    exact noStep ⟨t, ht⟩
  · intro noStep ⟨t, ht⟩
    exact noStep ⟨p t, (c.next s (p t)).mpr ⟨t, ht, rfl⟩⟩

namespace OrbitQuotient
variable {d : Nat} {sizes : Fin d → Nat} {S : Type} (oq : OrbitQuotient sizes S)

def Orbit (a b : S) : Prop :=
  ∃ p : GroupPerm sizes, oq.subgroup.mem p ∧ oq.rename p a = b

def setoid : Setoid S where
  r := oq.Orbit
  iseqv := {
    refl := fun s => ⟨GroupPerm.identity, oq.subgroup.mem_identity, oq.rename_identity s⟩
    symm := by
      rintro s t ⟨p, hp, rfl⟩
      exact ⟨p.inverse, oq.subgroup.mem_inverse p hp, oq.rename_inverse p s⟩
    trans := by
      rintro s t u ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
      exact ⟨p.then q, oq.subgroup.mem_then p q hp hq, oq.rename_then p q s⟩ }

def symProject (a : S) : Quotient oq.setoid :=
  Quotient.mk _ a

theorem symProject_rename {p : GroupPerm sizes} (hp : oq.subgroup.mem p) (a : S) :
    oq.symProject (oq.rename p a) = oq.symProject a := by
  have h : oq.symProject a = oq.symProject (oq.rename p a) :=
    Quotient.sound (show oq.Orbit a (oq.rename p a) from ⟨p, hp, rfl⟩)
  exact h.symm

theorem orbit_key_equivalent (a b : S) :
    oq.symProject a = oq.symProject b ↔ oq.Orbit a b := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound (show oq.setoid.r a b from h)

def reduced : System (Quotient oq.setoid) where
  initial q := ∃ a, oq.system.toSystem.initial a ∧ oq.symProject a = q
  next q r := ∃ a b, oq.symProject a = q ∧ oq.system.toSystem.next a b ∧ oq.symProject b = r
  safe q := Quotient.liftOn q oq.system.toSystem.safe (by
    rintro a b ⟨p, hp, rfl⟩
    exact propext (oq.safe_rename p hp a).symm)

theorem symmetry_certificate : Certificate oq.system.toSystem oq.reduced oq.symProject := by
  constructor
  · intro q; rfl
  · intro a q
    constructor
    · rintro ⟨x, b, hx, hn, hb⟩
      obtain ⟨p, hp, hpx⟩ := Quotient.exact hx
      refine ⟨oq.rename p b, ?_, (oq.symProject_rename hp b).trans hb⟩
      have h := oq.next_rename p hp x b hn
      rw [hpx] at h
      exact h
    · rintro ⟨b, hn, hb⟩
      exact ⟨a, b, rfl, hn, hb⟩
  · intro a; rfl

theorem optimization_correct :
    (∀ s, Reachable oq.system.toSystem s → oq.system.toSystem.safe s) ↔
    (∀ q, Reachable oq.reduced q → oq.reduced.safe q) :=
  safety_iff oq.symmetry_certificate

theorem specification_correct :
    (∀ s, Reachable (withStuttering oq.system.toSystem) s → oq.system.toSystem.safe s) ↔
    (∀ q, Reachable (withStuttering oq.reduced) q → oq.reduced.safe q) :=
  certificate_specification_correct oq.symmetry_certificate

theorem counterexample_lifts {q} (hq : Reachable oq.reduced q) (bad : ¬ oq.reduced.safe q) :
    ∃ s, Reachable oq.system.toSystem s ∧ oq.symProject s = q ∧ ¬ oq.system.toSystem.safe s :=
  certificate_counterexample_lifts oq.symmetry_certificate hq bad

theorem deadlock_preserved (s : S) :
    (¬ ∃ t, oq.system.toSystem.next s t) ↔ (¬ ∃ q, oq.reduced.next (oq.symProject s) q) :=
  certificate_deadlock_preserved oq.symmetry_certificate s

def constrainedReduced : ConstrainedSystem (Quotient oq.setoid) where
  toSystem := oq.reduced
  initSafe q := Quotient.liftOn q oq.system.initSafe (by
    rintro a b ⟨p, hp, rfl⟩
    exact propext (oq.initSafe_rename p hp a).symm)
  constraint q := Quotient.liftOn q oq.system.constraint (by
    rintro a b ⟨p, hp, rfl⟩
    exact propext (oq.constraint_rename p hp a).symm)
  actionConstraint q r := ∃ a b, oq.symProject a = q ∧ oq.system.toSystem.next a b ∧
    oq.system.actionConstraint a b ∧ oq.symProject b = r
  actionSafe q r := ∀ a b, oq.symProject a = q → oq.symProject b = r → oq.system.toSystem.next a b →
    oq.system.actionSafe a b

theorem symmetry_constrained_certificate :
    ConstrainedCertificate oq.system oq.constrainedReduced oq.symProject := by
  refine ⟨oq.symmetry_certificate.initial, oq.symmetry_certificate.next, oq.symmetry_certificate.observe,
    fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_⟩
  · intro a q
    constructor
    · rintro ⟨_, hc, x, y, hx, hxy, hac, hy⟩
      obtain ⟨p, hp, hpx⟩ := Quotient.exact hx
      let b := oq.rename p y
      have hnext : oq.system.toSystem.next a b := by
        have h := oq.next_rename p hp x y hxy
        rwa [hpx] at h
      have hact : oq.system.actionConstraint a b := by
        have h := (oq.actionConstraint_rename p hp x y).mpr hac
        rwa [hpx] at h
      have hqb : oq.symProject b = q := (oq.symProject_rename hp y).trans hy
      have hcb : oq.system.constraint b := by
        change oq.constrainedReduced.constraint (oq.symProject b)
        rw [hqb]
        exact hc
      exact ⟨b, hnext, hcb, hact, hqb⟩
    · rintro ⟨b, hn, hc, hac, rfl⟩
      exact ⟨⟨a, b, rfl, hn, rfl⟩, hc, ⟨a, b, rfl, hn, hac, rfl⟩⟩
  · intro a q
    constructor
    · intro h _ x y hx hy hxy
      obtain ⟨p, hp, hpx⟩ := Quotient.exact hx
      let b := oq.rename p y
      have hnext : oq.system.toSystem.next a b := by
        have hn := oq.next_rename p hp x y hxy
        rwa [hpx] at hn
      have hqb : oq.symProject b = q := (oq.symProject_rename hp y).trans hy
      have has := h b hnext hqb
      have hrew := (oq.actionSafe_rename p hp x y).mp
      rw [hpx] at hrew
      exact hrew has
    · intro h b hab hqb
      exact h ⟨a, b, rfl, hab, hqb⟩ a b rfl hqb hab

section Composed
variable {C : Type}

def composeProject (stageProject : C → S) (s : C) : Quotient oq.setoid :=
  oq.symProject (stageProject s)

theorem compose_certificate {concrete : System C} {stageProject : C → S}
    (stageCert : Certificate concrete oq.system.toSystem stageProject) :
    Certificate concrete oq.reduced (oq.composeProject stageProject) :=
  compose (p := stageProject) (q := oq.symProject) stageCert oq.symmetry_certificate

theorem compose_constrained_certificate {concrete : ConstrainedSystem C} {stageProject : C → S}
    (stageCert : ConstrainedCertificate concrete oq.system stageProject) :
    ConstrainedCertificate concrete oq.constrainedReduced (oq.composeProject stageProject) :=
  composeConstrained (p := stageProject) (q := oq.symProject) stageCert oq.symmetry_constrained_certificate

theorem compose_orbit_key_equivalent (stageProject : C → S) (s t : C) :
    oq.composeProject stageProject s = oq.composeProject stageProject t ↔
      oq.Orbit (stageProject s) (stageProject t) :=
  oq.orbit_key_equivalent (stageProject s) (stageProject t)

end Composed
end OrbitQuotient

/-- Build an `OrbitQuotient` directly from an `EquivRule.Model` under the full
product permutation group. -/
def Model.orbitQuotient {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (m : Model d sizes V A) : OrbitQuotient sizes (State V sizes A) where
  subgroup := PermSubgroup.full sizes
  system := m.constrainedConcrete
  rename := renameState
  rename_identity := renameState_identity
  rename_then := renameState_then
  rename_inverse := renameState_inverse
  next_rename := fun p _ s t h => (m.next_rename p s t).mpr h
  safe_rename := fun p _ s => m.safe_rename p s
  initSafe_rename := fun p _ s => m.initSafe_rename p s
  constraint_rename := fun p _ s => m.constraint_rename p s
  actionConstraint_rename := fun p _ s t => m.actionConstraint_rename p s t
  actionSafe_rename := fun p _ s t => m.actionSafe_rename p s t

end
end TlxOptimization.EquivRule

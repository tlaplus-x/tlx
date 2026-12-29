/- Closed applications discharge these obligations from the emitted before/after
IR. Restriction to reachable states accommodates inductive constant propagation. -/
set_option autoImplicit false
namespace TlxOptimization.PipelineRule
open TlxOptimization

def reachableSystem {S : Type} (m : System S) : System {s // Reachable m s} where
  initial s := m.initial s.val
  next s t := m.next s.val t.val
  safe s := m.safe s.val

theorem reachableSystem_all {S : Type} (m : System S) (s : {s // Reachable m s}) :
    Reachable (reachableSystem m) s := by
  obtain ⟨s, hs⟩ := s
  induction hs with
  | initial hi => exact .initial hi
  | @step s t hs hn ih => exact .step ih hn

theorem reachableSystem_safety {S : Type} (m : System S) :
    (∀ s, Reachable m s → m.safe s) ↔
    (∀ s, Reachable (reachableSystem m) s → (reachableSystem m).safe s) := by
  constructor
  · intro h s _
    exact h s.val s.property
  · intro h s hs
    exact h ⟨s, hs⟩ (reachableSystem_all m ⟨s, hs⟩)

structure Application {S A : Type} (b : System S) (a : System A) (p : S → A) where
  valid : S → Prop
  initialValid : ∀ s, b.initial s → valid s
  closed : ∀ s t, valid s → b.next s t → valid t
  initial : ∀ y, a.initial y ↔ ∃ x, b.initial x ∧ p x = y
  forward : ∀ s t, valid s → b.next s t → a.next (p s) (p t)
  backward : ∀ s y, valid s → a.next (p s) y → ∃ t, b.next s t ∧ p t = y
  observe : ∀ s, valid s → (b.safe s ↔ a.safe (p s))

namespace Application
variable {S A : Type} {b : System S} {a : System A} {p : S → A}
variable (c : Application b a p)
include c

theorem valid_reachable {s} (hs : Reachable b s) : c.valid s := by
  induction hs with
  | initial hi => exact c.initialValid _ hi
  | step _ hn ih => exact c.closed _ _ ih hn

theorem project_reachable {s} (hs : Reachable b s) : Reachable a (p s) := by
  induction hs with
  | initial hi => exact .initial ((c.initial _).mpr ⟨_, hi, rfl⟩)
  | step hs hn ih => exact .step ih (c.forward _ _ (c.valid_reachable hs) hn)

def project (s : {s // Reachable b s}) : {s // Reachable a s} :=
  ⟨p s.val, c.project_reachable s.property⟩

theorem certificate : Certificate (reachableSystem b) (reachableSystem a) c.project := by
  constructor
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx, hp⟩ := (c.initial y.val).mp hy
      exact ⟨⟨x, .initial hx⟩, hx, Subtype.ext hp⟩
    · rintro ⟨x, hx, he⟩
      exact (c.initial y.val).mpr ⟨x.val, hx, congrArg Subtype.val he⟩
  · intro s y
    constructor
    · intro hy
      obtain ⟨t, ht, hp⟩ := c.backward s.val y.val (c.valid_reachable s.property) hy
      exact ⟨⟨t, .step s.property ht⟩, ht, Subtype.ext hp⟩
    · rintro ⟨t, ht, he⟩
      have h := c.forward s.val t.val (c.valid_reachable s.property) ht
      change a.next (p s.val) y.val
      rw [← congrArg Subtype.val he]
      exact h
  · intro s
    exact c.observe s.val (c.valid_reachable s.property)
end Application

def liftProject {S A : Type} {b : System S} {a : System A} {p : S → A}
    (c : Certificate b a p) (s : {x // Reachable b x}) : {y // Reachable a y} :=
  ⟨p s.val, reachable_forward c s.property⟩

theorem liftReachableCertificate {S A : Type} {b : System S} {a : System A} {p : S → A}
    (c : Certificate b a p) :
    Certificate (reachableSystem b) (reachableSystem a) (liftProject c) := by
  constructor
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx, hp⟩ := (c.initial y.val).mp hy
      exact ⟨⟨x, .initial hx⟩, hx, Subtype.ext hp⟩
    · rintro ⟨x, hx, he⟩
      exact (c.initial y.val).mpr ⟨x.val, hx, congrArg Subtype.val he⟩
  · intro s y
    constructor
    · intro hy
      obtain ⟨t, ht, hp⟩ := (c.next s.val y.val).mp hy
      exact ⟨⟨t, .step s.property ht⟩, ht, Subtype.ext hp⟩
    · rintro ⟨t, ht, he⟩
      exact (c.next s.val y.val).mpr ⟨t.val, ht, congrArg Subtype.val he⟩
  · intro s
    exact c.observe s.val

def reachableConstrainedSystem {S : Type} (m : ConstrainedSystem S) :
    ConstrainedSystem {s // Reachable m.toSystem s} where
  toSystem := reachableSystem m.toSystem
  initSafe s := m.initSafe s.val
  constraint s := m.constraint s.val
  actionConstraint s t := m.actionConstraint s.val t.val
  actionSafe s t := m.actionSafe s.val t.val

theorem admitted_reachableConstrained_to_raw {S : Type} {m : ConstrainedSystem S}
    {s : {x // Reachable m.toSystem x}} (h : AdmittedReachable (reachableConstrainedSystem m) s) :
    AdmittedReachable m s.val := by
  induction h with
  | initial hi hc => exact .initial hi hc
  | step _ hn hc hac ih => exact .step ih hn hc hac

theorem admitted_raw_to_reachableConstrained {S : Type} {m : ConstrainedSystem S}
    {s : S} (h : AdmittedReachable m s) :
    AdmittedReachable (reachableConstrainedSystem m) ⟨s, admitted_implies_reachable m h⟩ := by
  induction h with
  | initial hi hc => exact .initial hi hc
  | step _ hn hc hac ih => exact .step ih hn hc hac

theorem reachableConstrainedSystem_safe {S : Type} (m : ConstrainedSystem S) :
    ConstrainedSafe m ↔ ConstrainedSafe (reachableConstrainedSystem m) := by
  constructor
  · rintro ⟨hInit, hStep⟩
    exact ⟨fun s hs => hInit s.val hs, fun s t hs hst => hStep s.val t.val (admitted_reachableConstrained_to_raw hs) hst⟩
  · rintro ⟨hInit, hStep⟩
    constructor
    · intro s hs
      exact hInit ⟨s, .initial hs⟩ hs
    · intro s t hs hst
      exact hStep ⟨s, admitted_implies_reachable m hs⟩ ⟨t, .step (admitted_implies_reachable m hs) hst⟩
        (admitted_raw_to_reachableConstrained hs) hst

theorem liftReachableConstrainedCertificate {S A : Type}
    {b : ConstrainedSystem S} {a : ConstrainedSystem A} {p : S → A}
    (c : ConstrainedCertificate b a p) :
    ConstrainedCertificate (reachableConstrainedSystem b) (reachableConstrainedSystem a)
      (liftProject c.toCertificate) := by
  have base := liftReachableCertificate c.toCertificate
  refine ⟨base.initial, base.next, base.observe,
    fun s => c.initObserve s.val, fun s => c.constraint s.val, ?_, ?_⟩
  · intro s y
    constructor
    · intro hy
      obtain ⟨t, ht, hct, hact, hpt⟩ := (c.admittedStep s.val y.val).mp hy
      exact ⟨⟨t, .step s.property ht⟩, ht, hct, hact, Subtype.ext hpt⟩
    · rintro ⟨t, ht, hct, hact, he⟩
      exact (c.admittedStep s.val y.val).mpr ⟨t.val, ht, hct, hact, congrArg Subtype.val he⟩
  · intro s y
    constructor
    · intro h hny
      refine (c.actionObserve s.val y.val).mp ?_ hny
      intro t ht hpt
      exact h ⟨t, .step s.property ht⟩ ht (Subtype.ext hpt)
    · intro h t ht he
      exact (c.actionObserve s.val y.val).mpr h t.val ht (congrArg Subtype.val he)

end TlxOptimization.PipelineRule

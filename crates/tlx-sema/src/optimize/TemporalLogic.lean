/- Shared propositional LTL, weak/strong fairness, and concrete periodic lasso
definitions reused across `TemporalSymCertificate.lean`,
`PartialTemporalSymCertificate.lean`, and `ErasedTemporalCertificate.lean`. -/
set_option autoImplicit false
namespace TlxOptimization
noncomputable section

/-- Propositional LTL formulas over indexed state and action atoms. -/
inductive LtlFormula (numState numAction : Nat) where
  | true_
  | false_
  | state (i : Fin numState)
  | action (j : Fin numAction)
  | not_ (φ : LtlFormula numState numAction)
  | and_ (φ ψ : LtlFormula numState numAction)
  | or_ (φ ψ : LtlFormula numState numAction)
  | always (φ : LtlFormula numState numAction)
  | eventually (φ : LtlFormula numState numAction)

/-- Evaluate an `LtlFormula` at position `n` along a trace, parameterized by
state-atom truth at each step and action-atom truth at each step index. -/
def evalLtlAt {numState numAction : Nat}
    (st : Fin numState → Nat → Prop) (act : Fin numAction → Nat → Prop) :
    LtlFormula numState numAction → Nat → Prop
  | .true_, _ => True
  | .false_, _ => False
  | .state i, n => st i n
  | .action j, n => act j n
  | .not_ φ, n => ¬ evalLtlAt st act φ n
  | .and_ φ ψ, n => evalLtlAt st act φ n ∧ evalLtlAt st act ψ n
  | .or_ φ ψ, n => evalLtlAt st act φ n ∨ evalLtlAt st act ψ n
  | .always φ, n => ∀ m, n ≤ m → evalLtlAt st act φ m
  | .eventually φ, n => ∃ m, n ≤ m ∧ evalLtlAt st act φ m

theorem evalLtlAt_iff_of_equiv {numState numAction : Nat}
    {st1 st2 : Fin numState → Nat → Prop} {act1 act2 : Fin numAction → Nat → Prop}
    (hst : ∀ i k, st1 i k ↔ st2 i k) (hact : ∀ j k, act1 j k ↔ act2 j k) :
    ∀ (φ : LtlFormula numState numAction) (n : Nat),
      evalLtlAt st1 act1 φ n ↔ evalLtlAt st2 act2 φ n
  | .true_, _ => Iff.rfl
  | .false_, _ => Iff.rfl
  | .state i, n => hst i n
  | .action j, n => hact j n
  | .not_ φ, n => not_congr (evalLtlAt_iff_of_equiv hst hact φ n)
  | .and_ φ ψ, n => and_congr (evalLtlAt_iff_of_equiv hst hact φ n) (evalLtlAt_iff_of_equiv hst hact ψ n)
  | .or_ φ ψ, n => or_congr (evalLtlAt_iff_of_equiv hst hact φ n) (evalLtlAt_iff_of_equiv hst hact ψ n)
  | .always φ, _ =>
      forall_congr' fun m => imp_congr_right fun _ => evalLtlAt_iff_of_equiv hst hact φ m
  | .eventually φ, _ =>
      exists_congr fun m => and_congr_right fun _ => evalLtlAt_iff_of_equiv hst hact φ m

/-- Weak (`strong = false`) or strong (`strong = true`) fairness condition on a
trace indexed by `Nat`. -/
def satisfiesFair (strong : Bool) (enabled taken : Nat → Prop) : Prop :=
  if strong then
    (∀ n, ∃ m, n ≤ m ∧ enabled m) → (∀ n, ∃ m, n ≤ m ∧ taken m)
  else
    ∀ n, (∀ m, n ≤ m → enabled m) → ∃ m, n ≤ m ∧ taken m

theorem satisfiesFair_iff_of_equiv {strong : Bool} {en1 en2 tk1 tk2 : Nat → Prop}
    (hen : ∀ m, en1 m ↔ en2 m) (htk : ∀ m, tk1 m ↔ tk2 m) :
    satisfiesFair strong en1 tk1 ↔ satisfiesFair strong en2 tk2 := by
  unfold satisfiesFair
  cases strong
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact forall_congr' fun _ =>
      imp_congr (forall_congr' fun m => imp_congr_right fun _ => hen m)
        (exists_congr fun m => and_congr_right fun _ => htk m)
  · simp only [↓reduceIte]
    exact imp_congr
      (forall_congr' fun _ => exists_congr fun m => and_congr_right fun _ => hen m)
      (forall_congr' fun _ => exists_congr fun m => and_congr_right fun _ => htk m)

/-- A concrete periodic lasso in `S` with prefix length `prefixLen` and positive
cycle length `cycleLen`. -/
structure ConcreteLasso (S : Type) where
  trace : Nat → S
  prefixLen : Nat
  cycleLen : Nat
  cycleLen_pos : 0 < cycleLen
  periodic : ∀ n, prefixLen ≤ n → trace (n + cycleLen) = trace n

def foldPeriodic {S : Type} (σ : Nat → S) (P L : Nat) : Nat → S :=
  fun n => if n < P then σ n else σ (P + (n - P) % L)

theorem foldPeriodic_lt {S : Type} (σ : Nat → S) {P L n : Nat} (h : n < P) :
    foldPeriodic σ P L n = σ n := by
  simp only [foldPeriodic, h, ↓reduceIte]

theorem foldPeriodic_ge {S : Type} (σ : Nat → S) {P L n : Nat} (h : P ≤ n) :
    foldPeriodic σ P L n = σ (P + (n - P) % L) := by
  have hnot : ¬ (n < P) := by omega
  simp only [foldPeriodic, hnot, ↓reduceIte]

theorem foldPeriodic_periodic {S : Type} (σ : Nat → S) (P L : Nat) (n : Nat) (h : P ≤ n) :
    foldPeriodic σ P L (n + L) = foldPeriodic σ P L n := by
  rw [foldPeriodic_ge σ (by omega), foldPeriodic_ge σ h]
  have hsub : n + L - P = (n - P) + L := by omega
  rw [hsub, Nat.add_mod_right]

end
end TlxOptimization

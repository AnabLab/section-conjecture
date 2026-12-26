import SectionConjecture.LogBound.Coding.OutputJets

/-!
# Normalization of the scalar operation on the enlarged output

Pocode 162–176 and trrank 185–195. The fixed scalar on the output
includes R!. The actual ramp and factorial coordinates are units
with their entire dependence on the displacements. Both finite
codes will use this same family at orders one through R.
-/

namespace SectionConjecture.LogBound.Coding.OutputJets

noncomputable section

open Equations.Jet JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters

variable {V : FI} {D J R d : ℕ} {z : output V → ℂ}

/-- Central values common to both sides and both paid switches.
Time, shutter, point coordinates and basis can still vary. -/
structure Base (D J : ℕ) (z : output V → ℂ) : Prop where
  binary : z (.inr 1) = 2
  ramp : z (.inr 2) ≠ 0
  denominator : D * z (.inr 3) = 1
  factorial : z (.inr 5) = J
  positive : 0 < J

namespace Base

variable (b : Base D J z)

include b in
theorem factorial_ne : z (.inr 5) ≠ 0 := by
  rw [b.factorial]
  exact Nat.cast_ne_zero.mpr b.positive.ne'

/-- Actual normalized multiplier before the fixed clearing scalar
and the period factor. -/
def unit (R d : ℕ) :=
  JetUnit.ramp d R z b.ramp b.factorial_ne
    (Units.mk0 (R.factorial : ℂ) (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'))

theorem unit_val :
    (b.unit R d).val = R.factorial * letter d z .u * letter d z .j ^ R := by
  rw [unit, JetUnit.ramp_val]
  simp only [Units.val_mk0, map_natCast]
  rfl

include b in
theorem settings (hd : d ≤ R) :
    (2 - letter d z .b) ^ R = 0 ∧ (letter d z .j - J) ^ R = 0 ∧
    (1 - D * letter d z .c) ^ R = 0 :=
  flat d z hd b.binary b.factorial b.denominator

/-- Bound every order using the same numerator and inverse bounds. -/
theorem conversion {C : ℝ}
    (h : (R.factorial : ℝ) * (1 + ‖z (.inr 2)‖) * (1 + J) ^ R ≤ C)
    (h' : ∀ i : Fin R, JetUnit.inversePrice (i.val + 1) (z (.inr 2)) * (R : ℝ) ^ R ≤ C)
    (i : Fin R) :
    JetBound C (b.unit R (i.val + 1)).val ∧ JetBound C (b.unit R (i.val + 1))⁻¹.val := by
  have hj : 1 ≤ ‖z (.inr 5)‖ := by
    rw [b.factorial, Complex.norm_natCast]
    exact_mod_cast b.positive
  refine JetUnit.ramp_jet _ _ _ _ _ _ hj ?_ ?_
  · simpa only [Units.val_mk0, Complex.norm_natCast, b.factorial] using h
  · simp only [Units.val_mk0, norm_inv, Complex.norm_natCast]
    have ht : (R.factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos R)
    have hi : (↑(i.val + 1) : ℝ) ≤ R := by exact_mod_cast i.isLt
    exact le_trans (mul_le_mul (mul_le_of_le_one_left (JetUnit.inversePrice_nonneg _ _) ht)
      (pow_le_pow_left₀ (by positivity) hi R) (by positivity)
      (JetUnit.inversePrice_nonneg _ _)) (h' i)

end Base
end
end SectionConjecture.LogBound.Coding.OutputJets

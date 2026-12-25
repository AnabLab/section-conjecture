import SectionConjecture.LogBound.TransportBounds.Fourier

/-!
# Logarithmic cost of one shared step

Section 23. Use the original two centre values. No radical,
marking or mode count enters the per-degree term.
-/

namespace SectionConjecture.LogBound.OrderedBounds

noncomputable section
open OAI.NumberTheory.Transcendence PadicSchanuel LocalWeights
open UltrametricAbsoluteValue


variable [UltrametricAbsoluteValue ℂ]

/-- A bound for the two endpoint absolute log sizes. -/
def size (x y : ℂˣ) : ℝ :=
  max |Real.log (ν x.val)| |Real.log (ν y.val)|

/-- The logarithmic allowance for a Taylor step. -/
def cost (D : ℕ) (x y : ℂˣ) : ℝ := ((3 * D : ℕ) : ℝ) * size x y

/-- The size is symmetric under reversing the branch. -/
theorem swap (x y : ℂˣ) : size x y = size y x := max_comm _ _

/-- Use a majorant at least one for all matrices. -/
theorem positive (x y : ℂˣ) : 1 ≤ Real.exp (size x y) :=
  Real.one_le_exp_iff.mpr ((abs_nonneg _).trans (le_max_left _ _))

/-- The same majorant bounds the radius loss and the offset. -/
theorem values (x y : ℂˣ) :
    ν x.val ≤ Real.exp (size x y) ∧ ν x.val⁻¹ ≤ Real.exp (size x y) := by
  have hx := ν.pos x.ne_zero
  constructor
  · exact (Real.log_le_iff_le_exp hx).mp ((le_abs_self _).trans (le_max_left _ _))
  · rw [map_inv₀]
    apply (Real.log_le_iff_le_exp (inv_pos.mpr hx)).mp
    rw [Real.log_inv]
    exact (neg_le_abs _).trans (le_max_left _ _)

/-- The multiplicative estimate used in the root transport. -/
theorem exp_cost (D : ℕ) (x y : ℂˣ) :
    Real.exp (cost D x y) = Real.exp (size x y) ^ (3 * D) :=
  Real.exp_nat_mul _ _

end
end SectionConjecture.LogBound.OrderedBounds

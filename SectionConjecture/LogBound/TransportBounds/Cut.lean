import SectionConjecture.LogBound.TransportBounds.Fourier

/-!
# Truncation and the displacement of the Taylor centre

Section 23. Each retained degree is strictly below the
cutoff. The shift matrix uses integer binomial coefficients.
-/

namespace SectionConjecture.LogBound.TransportBounds

noncomputable section
open OAI.NumberTheory.Transcendence MumfordTate.L PadicSchanuel
open OAI.LinearAlgebra.Matrix (truncatedMul truncatedMul_apply translateJet)
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open LocalTaylor LocalFourier Matrix PowerSeries
open scoped Kronecker

variable [UltrametricAbsoluteValue ℂ] {L : Type} {B : ℝ} (hB : 1 ≤ B)

include hB

/-- The one-unit offset is absorbed by the strict truncation. -/
theorem cut {F : Matrix L L ℂ⟦X⟧} (hf : Rate B 1 F) (D : ℕ) :
    EntrywiseNormBound (truncatedMul D F) (B ^ D) := by
  have hb := zero_le_one.trans hB
  refine ⟨pow_nonneg hb _, fun i j => ?_⟩
  rw [truncatedMul_apply]
  split
  · exact ((hf (i.1.val - j.1.val)).2 i.2 j.2).trans (pow_le_pow_right₀ hB (by omega))
  · rw [map_zero]
    exact pow_nonneg hb _

/-- The displacement also costs at most one power of B
per Taylor slot in both directions. -/
theorem shift (L : Type) [DecidableEq L] (D : ℕ) {x : ℂ} (hx : ν x ≤ B) :
    EntrywiseNormBound (translateJet L D x) (B ^ D) := by
  apply EntrywiseNormBound.kronecker_one
  refine ⟨pow_nonneg (zero_le_one.trans hB) _, fun i j => ?_⟩
  rw [shiftMatrix, of_apply, map_mul, map_pow]
  apply le_trans (mul_le_of_le_one_left (pow_nonneg (ν.nonneg _) _)
    (ultrametric.apply_natCast_le_one (by simp) (map_one ν)))
  exact (pow_le_pow_left₀ (ν.nonneg _) hx _).trans (pow_le_pow_right₀ hB (by omega))

end
end SectionConjecture.LogBound.TransportBounds

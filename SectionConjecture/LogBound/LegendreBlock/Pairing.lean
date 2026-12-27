import SectionConjecture.LogBound.LegendreBlock.Variation

/-!
# Rationality of the Hom pairing

A weight-one rank-two alternating pairing may carry a nonrational
scalar. It cancels against the dual in the four-dimensional block.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

open OAI.AlgebraicGeometry.ZilberPink Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Matrix
open scoped Kronecker

/-- The two-dimensional alternating form times its dual is rational
even when the original normalization is complex. -/
theorem alternating (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (unit : IsUnit Q) (sign : Qᵀ = -Q) :
    IsRationalPoint ℚ (Q ⊗ₖ Q⁻¹ᵀ) := by
  let J : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]
  let A := J.map (algebraMap ℚ ℂ)
  let b := Q 0 1
  have first : Q 0 0 = 0 := by
    have e : Q 0 0 = -Q 0 0 := congrFun (congrFun sign 0) 0
    linear_combination e / 2
  have last : Q 1 1 = 0 := by
    have e : Q 1 1 = -Q 1 1 := congrFun (congrFun sign 1) 1
    linear_combination e / 2
  have other : Q 1 0 = -Q 0 1 := congrFun (congrFun sign 0) 1
  have scale : Q = b • A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, J, b, first, last, other]
  have ne : b ≠ 0 := by
    intro z
    rw [z, zero_smul] at scale
    exact unit.ne_zero scale
  have dual : Q⁻¹ = b⁻¹ • Aᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [scale, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ne, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, J, mul_apply, Fin.sum_univ_two, one_apply]
  rw [dual, transpose_smul, transpose_transpose, scale, smul_kronecker, kronecker_smul,
    smul_smul, mul_inv_cancel₀ ne, one_smul]
  refine isRationalPoint_matrix_iff_range.mpr ⟨J ⊗ₖ J, ?_⟩
  ext i j
  exact map_mul (algebraMap ℚ ℂ) _ _

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {H : Hall}

/-- The rationality clause of the polarization on the common Hom. -/
theorem rational {L : Coeff (LegendreFamily.line E).H (Fin 2)}
    (f₁ f₂ : Pass H (LegendreFamily.line E).H) (good : L.Good) (weight : L.w = 1) :
    IsRationalPoint ℚ (Complex.I ^ (hom L f₁ f₂).w • (hom L f₁ f₂).B.Q) := by
  rw [hom_weight, zpow_zero, one_smul, hom, Coeff.tensor_B_Q, Coeff.dual_B_Q,
    Coeff.pull_B, Coeff.pull_B]
  apply alternating _ L.B.isUnit
  simpa only [weight, zpow_one, neg_one_smul] using good.sign

end SectionConjecture.LogBound.LegendreBlock

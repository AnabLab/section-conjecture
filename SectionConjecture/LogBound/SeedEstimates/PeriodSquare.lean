import SectionConjecture.LogBound.SeedEstimates.VertexPlays

/-!
# Transport a splitting along a period square

A fixed rational splitting gives a complex splitting pointwise on
the de Rham side. Uniformity will be obtained on the compact window.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period
open scoped LaurentSeries

namespace PeriodBound

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] in
theorem right_complex (B : Matrix J I ℚ) (h : Function.Surjective B.mulVec) :
    ∃ C : Matrix I J ℂ, B.map (algebraMap ℚ ℂ) * C = 1 := by
  obtain ⟨C, hc⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  refine ⟨C.map (algebraMap ℚ ℂ), ?_⟩
  rw [← Matrix.map_mul, hc, Matrix.map_one] <;> simp

theorem left_complex (B : Matrix J I ℚ) (h : Function.Injective B.mulVec) :
    ∃ C : Matrix I J ℂ, C * B.map (algebraMap ℚ ℂ) = 1 := by
  obtain ⟨L, hL⟩ := B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  have e : LinearMap.toMatrix' L * B = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro v
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
    exact LinearMap.congr_fun hL _
  refine ⟨(LinearMap.toMatrix' L).map (algebraMap ℚ ℂ), ?_⟩
  rw [← Matrix.map_mul, e, Matrix.map_one] <;> simp

variable {X : GL I ℂ} {Y : GL J ℂ} {A B : Matrix J I ℂ} {C : Matrix I J ℂ}

theorem inverse_square (sq : Y.val * A = B * X.val) :
    A * X⁻¹.val = Y⁻¹.val * B := by
  calc
    _ = Y⁻¹.val * (Y.val * A) * X⁻¹.val := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    _ = _ := by rw [sq, ← Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem right_dr (sq : Y.val * A = B * X.val) (h : B * C = 1) :
    A * (X⁻¹.val * C * Y.val) = 1 := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, inverse_square sq, Matrix.mul_assoc _ B, h,
    Matrix.mul_one, Units.inv_mul]

theorem left_dr (sq : Y.val * A = B * X.val) (h : C * B = 1) :
    X⁻¹.val * C * Y.val * A = 1 := by
  rw [Matrix.mul_assoc, sq, ← Matrix.mul_assoc, Matrix.mul_assoc _ C, h,
    Matrix.mul_one, Units.inv_mul]

end PeriodBound
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

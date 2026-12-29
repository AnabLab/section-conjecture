import SectionConjecture.LogBound.SeedEstimates.GradedChoice
import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix

/-!
# The dual series frame

Addendum, Proposition "The moving system" (M3). The determinant at the
origin is a unit on the fixed base. At every marked evaluation the analytic
inverse and the evaluated formal inverse give the same Taylor matrix.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open PowerSeries OAI.NumberTheory.Transcendence Filter Topology
open scoped PowerSeries

variable {R α : Type} [CommRing R] {m : ℕ}

/-- The extra series assertion needed to apply the image node on the dual and
to dualize back. First localize at the input determinant if necessary. -/
theorem HasSeriesFrame.dual {W : Set α} {φ : α → R →+* ℂ}
    {P : Matrix (Fin m) (Fin m) R⟦X⟧} {Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hs : HasSeriesFrame W φ P Φ) (hP : IsUnit (P.map PowerSeries.constantCoeff).det)
    (ha : ∀ y ∈ W, ∀ i j, AnalyticAt ℂ (fun s => Φ y s i j) 0) :
    HasSeriesFrame W φ (P⁻¹).transpose (fun y s => ((Φ y s)⁻¹).transpose) := by
  intro y hy
  have h0 : Φ y 0 = (P.map constantCoeff).map (φ y) := by
    ext i j
    have h := congrArg constantCoeff (hs y hy i j)
    rw [constantCoeff_taylorSeries, ← coeff_zero_eq_constantCoeff,
      coeff_map, coeff_zero_eq_constantCoeff] at h
    exact h
  have hd : (Φ y 0).det ≠ 0 := by
    rw [h0, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (hP.map (φ y)).ne_zero
  let T := Matrix.of fun i j => taylorSeries 0 (fun z => (Φ y z)⁻¹ i j)
  have hmul : P.map (PowerSeries.map (φ y)) * T = 1 := by
    have hi := analyticAt_matrix_inv (Φ y) (ha y hy) hd
    ext i j : 1
    simp only [Matrix.mul_apply, Matrix.map_apply, ← hs y hy, T, Matrix.of_apply]
    simp_rw [← taylorSeries_fun_mul (ha y hy _ _) (hi _ _)]
    rw [← taylorSeries_fun_sum (fun _ _ => (ha y hy _ _).fun_mul (hi _ _))]
    have heq : (fun z => (Φ y z * (Φ y z)⁻¹) i j) =ᶠ[𝓝 0]
        fun _ => (1 : Matrix (Fin m) (Fin m) ℂ) i j := by
      filter_upwards [(analyticAt_det _ (ha y hy)).continuousAt.eventually_ne hd] with z hz
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz)]
    simp only [← Matrix.mul_apply, taylorSeries_congr heq, taylorSeries_const]
    simp [Matrix.one_apply, apply_ite PowerSeries.C]
  have hu : IsUnit P.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    exact hP
  have hinv : (P⁻¹).map (PowerSeries.map (φ y)) * P.map (PowerSeries.map (φ y)) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  intro i j
  exact congrArg (fun A => A j i) (left_inv_eq_right_inv hinv hmul).symm

end SectionConjecture.LogBound.SeedEstimates.NodeFrame

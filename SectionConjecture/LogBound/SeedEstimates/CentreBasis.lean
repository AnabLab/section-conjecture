import SectionConjecture.LogBound.SeedEstimates.ImageOpen
import SectionConjecture.LogBound.SeedEstimates.TaylorProduct

/-!
# The central determinant before analytic saturation

The lower bound needed to construct the saturated frame is on its
prescribed value at zero. Read that determinant from the algebraic
series before constructing any analytic output frame.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame.GradedChoice

open PowerSeries
open scoped PowerSeries

variable {m n : ℕ} {R α : Type} [CommRing R] (q : GradedChoice m n)
    (f : Matrix (Fin n) (Fin m) R) {P : Matrix (Fin m) (Fin m) R⟦X⟧}
    {W : Set α} {φ : α → R →+* ℂ} {Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ}

/-- In a marking, the central projection uses the specialized leading
coefficients, with the very same row order. -/
theorem stepProj0_eq (hs : HasSeriesFrame W φ P Φ)
    {y : α} (hy : y ∈ W) (ha : ∀ i j, AnalyticAt ℂ (fun z => Φ y z i j) 0) (p : ℤ) :
    stepProj0 (f.map (φ y)) Φ q.e q.σ q.ρ q.a p y =
      q.projection (f.map PowerSeries.C * P) (φ y) p := by
  simp only [stepProj0, projection, leadAt, rowSel, q.coeffAt_stepMinor f hs hy ha]

theorem central_det {d : Fin m → ℤ} (tests : q.Tests d (f.map PowerSeries.C * P))
    (hs : HasSeriesFrame W φ P Φ) {y : α} (hy : y ∈ W)
    (ha : ∀ i j, AnalyticAt ℂ (fun z => Φ y z i j) 0) :
    (Matrix.of fun i j =>
      Matrix.mulVec (stepProj0 (f.map (φ y)) Φ q.e q.σ q.ρ q.a (q.e j) y) (q.vector j) i).det =
      φ y ((q.output (f.map PowerSeries.C * P)).map constantCoeff).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  rw [Matrix.of_apply, q.stepProj0_eq f hs hy ha, vector, Matrix.mulVec_single_one,
    Matrix.col_apply, q.projection_entry, Matrix.map_apply, Matrix.map_apply]
  refine (div_eq_iff ((tests.lead (q.e j)).map (φ y)).ne_zero).mpr ?_
  rw [← map_mul]
  exact congrArg (φ y) (regularRatio_zero _ _ _ (tests.lead (q.e j))).symm

end SectionConjecture.LogBound.SeedEstimates.NodeFrame.GradedChoice

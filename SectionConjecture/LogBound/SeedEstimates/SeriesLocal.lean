import SectionConjecture.LogBound.SeedEstimates.LeadingBasis

/-!
# The determinant test for the output series on a principal open

Recover the numerator of each column at zero by multiplying that
column by its selected leading coefficient. All tests on this matrix
can therefore be imposed over the original coefficient ring.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open Matrix PowerSeries
open scoped PowerSeries

variable {R S : Type} [CommRing R] [CommRing S]

/-- Central reading of a Cramer ratio with unit leading denominator. -/
theorem regularRatio_zero (a : ℕ) (N D : R⟦X⟧) (h : IsUnit (coeff a D)) :
    constantCoeff (regularRatio a N D) * coeff a D = coeff a N := by
  have h0 (A : R⟦X⟧) : constantCoeff (dropSeries a A) = coeff a A := by
    rw [← coeff_zero_eq_constantCoeff_apply, dropSeries, coeff_mk, zero_add]
  have hu : IsUnit (dropSeries a D) := isUnit_iff_constantCoeff.mpr (by rwa [h0])
  rw [← h0 D, ← h0 N, ← map_mul, regularRatio, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

namespace GradedChoice

variable {m n : ℕ} (q : GradedChoice m n) (B : Matrix (Fin n) (Fin m) R⟦X⟧)

theorem scaled_eq (h : ∀ p, IsUnit (q.leadAt B p)) :
    (q.output B).map constantCoeff * diagonal (fun j => q.leadAt B (q.e j)) = q.scaledAt B := by
  ext i j
  rw [mul_diagonal]
  exact regularRatio_zero _ _ _ (h (q.e j))

theorem basis_of_scaled (h : ∀ p, IsUnit (q.leadAt B p)) (hs : IsUnit (q.scaledAt B).det) :
    IsUnit ((q.output B).map constantCoeff).det := by
  rw [← q.scaled_eq B h, det_mul] at hs
  exact isUnit_of_mul_isUnit_left hs

theorem map_minorAt (φ : R →+* S) (p) (τ : StepIx q.e p → Fin n) :
    q.minorAt (B.map (PowerSeries.map φ)) p τ = PowerSeries.map φ (q.minorAt B p τ) := by
  rw [minorAt, submatrix_map, submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

theorem map_scaledAt (φ : R →+* S) :
    q.scaledAt (B.map (PowerSeries.map φ)) = (q.scaledAt B).map φ := by
  ext i j
  simp only [scaledAt, of_apply, Matrix.map_apply]
  have h (i j : Fin n) :
      q.numeratorAt (B.map (PowerSeries.map φ)) i j =
        PowerSeries.map φ (q.numeratorAt B i j) := by
    simp only [numeratorAt, map_sum, map_minorAt, apply_ite (PowerSeries.map φ), map_zero]
  exact (congrArg (coeff (q.a (q.e j))) (h i j)).trans (coeff_map _ _ _)

end GradedChoice
end SectionConjecture.LogBound.SeedEstimates.NodeFrame

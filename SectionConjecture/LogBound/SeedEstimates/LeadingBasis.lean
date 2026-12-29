import SectionConjecture.LogBound.SeedEstimates.FiniteSteps
import SectionConjecture.LogBound.SeedEstimates.SelectMinors
import SectionConjecture.LogBound.SeedEstimates.ProjectedColumns

/-!
# One determinant for the limiting frame

Choose coordinate vectors over the fraction field of the base. Clearing
the denominator in each column gives a determinant in the original ring.
This is the extra nonvanishing test for the outgoing frame.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame.GradedChoice

open Matrix PowerSeries
open scoped PowerSeries

variable {m n : ℕ} {R K : Type} [CommRing R] [Field K]
    (q : GradedChoice m n) (B : Matrix (Fin n) (Fin m) R⟦X⟧)

/-- Central numerator matrix, with no inverses taken. -/
def scaledAt : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => coeff (q.a (q.e j)) (q.numeratorAt B i j)

/-- The projection given by the leading coefficients of the row minors. -/
def projection (φ : R →+* K) (p : ℤ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun i (l : StepIx q.e p) =>
    φ (coeff (q.a p) (q.minorAt B p (Function.update (q.ρ p) l i))) / φ (q.leadAt B p)) *
    Matrix.of (fun l i => if q.ρ p l = i then (1 : K) else 0)

theorem projection_rank (φ : R →+* K) (p : ℤ) (hlead : φ (q.leadAt B p) ≠ 0) :
    Fintype.card (StepIx q.e p) ≤ (q.projection B φ p).rank := by
  refine rank_ratio_projection (fun τ => φ (coeff (q.a p) (q.minorAt B p τ))) (q.ρ p) hlead ?_
  intro τ hτ
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hτ
  have h : q.minorAt B p τ = 0 := by
    apply Matrix.det_zero_of_row_eq hne
    funext l
    simp only [submatrix_apply, hij]
  rw [h, map_zero, map_zero]

theorem projection_entry (φ : R →+* K) (i j : Fin n) :
    q.projection B φ (q.e j) i (q.v j) =
      φ (q.scaledAt B i j) / φ (q.leadAt B (q.e j)) := by
  simp [projection, Matrix.mul_apply, scaledAt, numeratorAt, map_sum, Finset.sum_div,
    apply_ite, ite_div]

/-- The column choices can be fixed before any complex evaluation. -/
theorem choose_vectors [IsDomain R] {d : Fin m → ℤ} (h : q.Orders d B) :
    ∃ r : GradedChoice m n, r.Orders d B ∧ (r.scaledAt B).det ≠ 0 := by
  let ι := algebraMap R (FractionRing R)
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨v,hv⟩ := exists_projected_columns q.e (q.projection B ι)
    (fun p => q.projection_rank B ι p ((map_ne_zero_iff ι hi).mpr (h.lead p)))
  let r := {q with v := v}
  have hmat : (Matrix.of fun i j => q.projection B ι (q.e j) i (v j)) =
      (r.scaledAt B).map ι * diagonal (fun j => (ι (q.leadAt B (q.e j)))⁻¹) := by
    ext i j
    rw [mul_diagonal, Matrix.map_apply, ← div_eq_mul_inv]
    exact r.projection_entry B ι i j
  refine ⟨r, ⟨h.degree,h.rank,h.low,h.lead,h.fullLow,h.fullLead⟩, ?_⟩
  rw [hmat, det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hv
  exact fun hz => hv (by rw [hz, map_zero, zero_mul])

end SectionConjecture.LogBound.SeedEstimates.NodeFrame.GradedChoice

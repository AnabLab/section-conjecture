import SectionConjecture.LogBound.SeedEstimates.CompactImage
import SectionConjecture.LogBound.SeedCategory.PivotStrata
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.IntegralFrames

/-!
# Rank and denominator tests at an arbitrary point of the open

For M3 of the Addendum, Proposition `prop:moving`. Clear denominators over
the original ring. The rank inequalities persist under any map to a field,
and the output is invertible over the specialized power series ring.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation SeedCategory PowerSeries
open scoped PowerSeries LaurentSeries

variable {R K : Type} [CommRing R] [Field K] {m n : ℕ}
    (q : GradedChoice m n) (d : Fin m → ℤ)

namespace GradedChoice

variable (B : Matrix (Fin n) (Fin m) R⟦X⟧)

/-- Removal of a common power of X in the coefficient ring, before evaluation. -/
private theorem restore (a : ℕ) (N : R⟦X⟧) (hN : ∀ k < a, coeff k N = 0) :
    (X : R⟦X⟧) ^ a * dropSeries a N = N := by
  ext k
  rw [coeff_X_pow_mul', dropSeries, coeff_mk]
  split
  · next h => rw [Nat.sub_add_cancel h]
  · next h => rw [hN k (lt_of_not_ge h)]

/-- Clear the selected denominator without cancelling a nonunit of the base. -/
theorem ratio_cross (h : q.Tests d B) (i j : Fin n) :
    q.output B i j * q.minorAt B (q.e j) (q.ρ (q.e j)) = q.numeratorAt B i j := by
  let p := q.e j
  let t := q.a p
  let D := q.minorAt B p (q.ρ p)
  let N := q.numeratorAt B i j
  have hn : ∀ k < t, coeff k N = 0 := by
    intro k hk
    unfold N
    rw [numeratorAt, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    split
    · exact h.low p _ k hk
    · exact map_zero _
  have hu : IsUnit (dropSeries t D) := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, dropSeries, coeff_mk,
      zero_add]
    exact h.lead p
  change regularRatio t N D * D = N
  calc
    _ = regularRatio t N D * (X ^ t * dropSeries t D) := by rw [restore _ _ (h.low p (q.ρ p))]
    _ = X ^ t * dropSeries t N := by
      rw [mul_left_comm, regularRatio, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
    _ = N := restore t N hn

/-- The larger minors vanish after specializing, even at a nongeneric point. -/
theorem image_rank (h : q.Tests d B) (φ : R →+* K) (p : ℤ) :
    ((Pivot.spec φ B).submatrix id (Subtype.val : StepIx d p → Fin m)).rank ≤
      Fintype.card (StepIx q.e p) := by
  by_contra! hlt
  obtain ⟨I, J, hne⟩ := (Matrix.le_rank_iff_minor _ _).mp hlt
  let ψ := (algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map φ)
  apply hne
  change ((B.submatrix I (fun l => (J l).1)).map ψ).det = 0
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h.rank p I J, map_zero]

/-- The output basis survives specialization over the integral lattice. -/
theorem output_unit (h : q.Tests d B) (φ : R →+* K) :
    IsUnit ((q.output B).map (PowerSeries.map φ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_constantCoeff, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, RingHom.map_det, RingHom.mapMatrix_apply]
  exact h.basis.map φ

end GradedChoice
end SectionConjecture.LogBound.SeedEstimates.NodeFrame

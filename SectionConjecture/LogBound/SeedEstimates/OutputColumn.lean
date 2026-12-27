import SectionConjecture.LogBound.SeedEstimates.SpecTests

/-!
# Membership of the normalized columns in the Laurent image

Addendum, Proposition "The moving system" (M3). Each row-replacement
numerator specializes to a combination of columns of the required
degree. The leading unit makes the denominator nonzero in the Laurent
field at every specialization.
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

/-- Row replacement gives a column of the selected block times its pivot adjugate. -/
private theorem adjugate_column {I J : Type} [Fintype J] [DecidableEq J]
    (N : Matrix I J R) (ρ : J → I) (i : I) (l : J) :
    (N.submatrix (Function.update ρ l i) id).det =
      (N * (N.submatrix ρ id).adjugate) i l := by
  have hrow : N.submatrix (Function.update ρ l i) id =
      (N.submatrix ρ id).updateRow l (N i) := by
    ext a b
    by_cases ha : a = l
    · subst a; simp
    · simp [ha, Function.update_of_ne]
  rw [hrow, ← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

private theorem minor_vector (h : q.Tests d B) (ψ : R⟦X⟧ →+* K) (p : ℤ)
    (l : StepIx q.e p) :
    (fun i => ψ (q.minorAt B p (Function.update (q.ρ p) l i))) ∈
      push (B.map ψ) (std d) p := by
  let N := B.submatrix id (fun k : StepIx q.e p => q.σ k.1)
  have eq : (fun i => ψ (q.minorAt B p (Function.update (q.ρ p) l i))) =
      ∑ k : StepIx q.e p,
        ψ ((N.submatrix (q.ρ p) id).adjugate k l) • (B.map ψ).col (q.σ k.1) := by
    funext i
    change ψ ((N.submatrix (Function.update (q.ρ p) l i) id).det) = _
    rw [adjugate_column]
    simp [N, Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [eq]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  rw [← Matrix.mulVec_single_one]
  exact Maps.to_push (single_std.mpr (by rw [h.degree]; exact k.2))

/-- At a graded image node the normalized output column lies in the
prescribed step of the specialized Laurent image. -/
theorem output_col (h : q.Tests d B) (φ : R →+* K) (j : Fin n) :
    (Pivot.spec φ (q.output B)).col j ∈ push (Pivot.spec φ B) (std d) (q.e j) := by
  let ψ := (algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map φ)
  let p := q.e j
  let D := q.minorAt B p (q.ρ p)
  have hD : ψ D ≠ 0 := by
    have hi : Function.Injective (algebraMap K⟦X⟧ K⸨X⸩) := HahnSeries.ofPowerSeries_injective
    rw [RingHom.comp_apply, map_ne_zero_iff _ hi]
    intro hz
    apply ((h.lead p).map φ).ne_zero
    rw [← coeff_map]
    change coeff (q.a p) (PowerSeries.map φ D) = 0
    rw [hz, map_zero]
  have eq : ψ D • (Pivot.spec φ (q.output B)).col j =
      ∑ l : StepIx q.e p, if q.ρ p l = q.v j then
        (fun i => ψ (q.minorAt B p (Function.update (q.ρ p) l i))) else 0 := by
    funext i
    change ψ D * ψ (q.output B i j) = _
    rw [mul_comm, ← map_mul, q.ratio_cross d B h, numeratorAt, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : q.ρ p l = q.v j
    · rw [ite_eq_left hl, ite_eq_left hl]
    · rw [ite_eq_right hl, ite_eq_right hl, map_zero]
      rfl
  apply (Submodule.smul_mem_iff _ hD).mp
  rw [eq]
  refine Submodule.sum_mem _ fun l _ => ?_
  split
  · exact q.minor_vector d B h ψ p l
  · exact Submodule.zero_mem _

end GradedChoice
end SectionConjecture.LogBound.SeedEstimates.NodeFrame

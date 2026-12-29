import SectionConjecture.LogBound.SeedEstimates.GradedChoice

/-!
# Specializing an order-normalized Cramer ratio

For M3 of the Addendum, Proposition `prop:moving`. The leading coefficient of
the chosen minor is a unit on one open. At a marked point, the formal ratio
then agrees with the holomorphic extension computed from the punctured disc.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open PowerSeries OAI.NumberTheory.Transcendence Filter Topology
open scoped PowerSeries

variable {R : Type} [CommRing R]

private theorem map_dropSeries {L : Type} [CommRing L] (φ : R →+* L) (a : ℕ)
    (D : R⟦X⟧) : PowerSeries.map φ (dropSeries a D) = dropSeries a (PowerSeries.map φ D) := by
  ext
  simp only [dropSeries, coeff_map, coeff_mk]

private theorem isUnit_dropSeries {a : ℕ} {D : R⟦X⟧} (h : IsUnit (coeff a D)) :
    IsUnit (dropSeries a D) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, dropSeries, coeff_mk,
    zero_add]
  exact h

/-- A unit leading coefficient suffices over the localized ring. -/
theorem regularRatio_map {L : Type} [CommRing L] (φ : R →+* L) (a : ℕ)
    (N D : R⟦X⟧) (h : IsUnit (coeff a D)) :
    PowerSeries.map φ (regularRatio a N D) =
      regularRatio a (PowerSeries.map φ N) (PowerSeries.map φ D) := by
  have hu := isUnit_dropSeries h
  rw [regularRatio, regularRatio, map_mul, ← map_dropSeries, ← map_dropSeries]
  congr 1
  refine left_inv_eq_right_inv ?_ (Ring.mul_inverse_cancel _ (hu.map (PowerSeries.map φ)))
  rw [← map_mul, Ring.inverse_mul_cancel _ hu, map_one]

/-- The lower coefficients only need to vanish after specialization. -/
theorem regularRatio_eq (φ : R →+* ℂ) (a : ℕ) (N D : R⟦X⟧)
    (h : IsUnit (coeff a D))
    (hlo : ∀ k < a, φ (coeff k D) = 0)
    (z : ℂ⟦X⟧) (hz : PowerSeries.map φ D * z = PowerSeries.map φ N) :
    PowerSeries.map φ (regularRatio a N D) = z := by
  have hu : IsUnit (dropSeries a (PowerSeries.map φ D)) := by
    rw [← map_dropSeries]
    exact (isUnit_dropSeries h).map _
  have hD : PowerSeries.map φ D = X ^ a * dropSeries a (PowerSeries.map φ D) := by
    ext k
    rw [coeff_X_pow_mul', dropSeries, coeff_mk]
    split
    · next hka => rw [Nat.sub_add_cancel hka]
    · next hka => rw [coeff_map, hlo k (lt_of_not_ge hka)]
  have hN : dropSeries a (PowerSeries.map φ N) = dropSeries a (PowerSeries.map φ D) * z := by
    ext k
    rw [dropSeries, coeff_mk, ← hz]
    conv_lhs => rw [hD, mul_assoc, coeff_X_pow_mul]
  rw [regularRatio_map φ a N D h, regularRatio, hN, mul_comm _ z,
    Ring.mul_inverse_cancel_right _ _ hu]

/-- Specialize the algebraic ratio to the Taylor series of a holomorphically extended
quotient. The quotient identity need only hold on a punctured neighbourhood. -/
theorem taylor_regularRatio (φ : R →+* ℂ) (a : ℕ) (N D : R⟦X⟧)
    (h : IsUnit (coeff a D)) (hlo : ∀ k < a, φ (coeff k D) = 0)
    (u v w : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0)
    (hw : AnalyticAt ℂ w 0)
    (hN : taylorSeries 0 u = PowerSeries.map φ N)
    (hD : taylorSeries 0 v = PowerSeries.map φ D)
    (hvw : ∀ᶠ z in 𝓝[≠] (0 : ℂ), v z * w z = u z) :
    taylorSeries 0 w = PowerSeries.map φ (regularRatio a N D) := by
  have hg : v * w =ᶠ[𝓝 (0 : ℂ)] u := by
    filter_upwards [eventually_nhdsWithin_iff.mp hvw] with z hz
    by_cases h0 : z = 0
    · subst z
      exact tendsto_nhds_unique
        ((hv.continuousAt.mul hw.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
        ((hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (hvw.mono fun _ e => e.symm))
    · exact hz h0
  symm
  apply regularRatio_eq φ a N D h hlo
  rw [← hD, ← hN, ← taylorSeries_mul hv hw, taylorSeries_congr hg]

end SectionConjecture.LogBound.SeedEstimates.NodeFrame

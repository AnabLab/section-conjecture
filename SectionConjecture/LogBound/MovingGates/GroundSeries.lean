import SectionConjecture.LogBound.MovingGates.QuotientPrice

/-!
# Arc estimates over a fixed number field

Trperiod 886–920 and Proof-Bands §3. The integrality and vanishing
are checked in the algebraic closure, but the series which are
truncated and transmitted must stay in the original number field.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds PowerSeries Real

variable {F : Type} [Field F] (ι : F →+* qbar)
  {p : Nat.Primes} {b : ℕ} {B L : ℝ} {f : PowerSeries F}

/-- Lift each complex embedding of F across the chosen inclusion in the algebraic closure. -/
theorem Arch.conjugate [NumberField F] (ha : Arch B L (map ι f)) (σ : F →ₐ[ℚ] ℂ) (i : ℕ) :
    ‖σ (PowerSeries.coeff i f)‖ ≤ exp (B + L * i) := by
  let : Algebra F qbar := ι.toAlgebra
  let : Algebra F ℂ := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F qbar := .of_algebraMap_eq' (RingHom.ext_rat _ _)
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := qbar) F
  let ρ := IsAlgClosed.lift (R := F) (S := qbar) (M := ℂ)
  have h := ha ⟨none, ρ.toRingHom⟩ rfl i
  rw [PowerSeries.coeff_map] at h
  change ‖ρ (algebraMap F qbar (PowerSeries.coeff i f))‖ ≤ _ at h
  rw [ρ.commutes] at h
  exact h

/-- Descend the p-free clearing through the inclusion of F. -/
theorem ground_clear (hd : Clears p b (map ι f)) {i n : ℕ} (hi : i ≤ n) :
    IsIntegral ℤ (((multiplier p n ^ b : ℕ) : F) * PowerSeries.coeff i f) := by
  apply (isIntegral_algHom_iff ι.toIntAlgHom ι.injective).mp
  change IsIntegral ℤ (ι _)
  rw [map_mul, map_natCast, Nat.cast_pow, ← coeff_map]
  exact hd.through hi

/-- Divide over F. Uniqueness identifies its image with the quotient
which has the p-free clearing and complex slope estimates. -/
theorem ground_quotient {θ : F} (h0 : θ ≠ 0) (R : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {p : Nat.Primes} {b : ℕ} {B L : ℝ} {f : PowerSeries F},
      0 ≤ L → Clears p b (map ι f) → Arch B L (map ι f) →
      (∀ v : Emb qbar, v.base ≠ none → v.abv (ι θ) < 1 →
        v.base = some p ∧ Jet.Vanishes (ι θ) (map ι f) v R) →
      ∃ g : PowerSeries F, f = (X - C θ) ^ R * g ∧ Clears p b (map ι g) ∧
        Arch (B + C₀) (L + C₀) (map ι g) := by
  obtain ⟨C₀, hC, hq⟩ := quotient_price (show ι θ ≠ 0 from
    (map_ne_zero_iff ι ι.injective).mpr h0) R
  refine ⟨C₀, hC, ?_⟩
  intro p b B L f hL hd ha hj
  obtain ⟨g, hg, h⟩ := hq hL hd ha hj
  have hu : IsUnit ((X - C θ) ^ R) :=
    (isUnit_iff_constantCoeff.mpr (by simp [h0])).pow R
  obtain ⟨u, he⟩ := hu.dvd (a := f)
  refine ⟨u, he, ?_⟩
  have he' := congrArg (PowerSeries.map ι) he
  rw [map_mul, hg, map_pow, map_sub, map_X, map_C] at he'
  have hv : IsUnit ((X - C (ι θ)) ^ R) := by
    simpa only [map_pow, map_sub, map_X, map_C] using hu.map (PowerSeries.map ι)
  rw [← hv.mul_right_inj.mp he']
  exact h

end
end SectionConjecture.LogBound.MovingGates.Radial

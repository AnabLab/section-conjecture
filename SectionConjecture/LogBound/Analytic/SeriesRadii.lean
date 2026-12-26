import OAI.NumberTheory.ShaAV.Analytic.At

/-!
# Inverses and absolute convergence of convergent power series

A power series over `ℂ` in finitely many variables is *convergent* here if its coefficients grow at
most geometrically in the total degree. This file proves the two estimates of step N4 in H9 of
issue #2098, as specified in issue #3230:

* `IsConvergent.inv`: the inverse of a convergent series with nonzero constant term is convergent;
* `IsConvergent.summable`: a convergent series converges absolutely at every point of one polydisk
  of positive radius.

The inverse is handled by the analytic toolkit of `OAI.NumberTheory.ShaAV.Analytic` at the
archimedean absolute value `World.inf (RingEquiv.refl ℂ)`: `SeriesRadii.hasSeriesAt_of_bound` and
`SeriesRadii.bound_of_hasSeriesAt` translate between geometric coefficient bounds and expansions
at the origin.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Analytic

open MvPowerSeries

variable {σ : Type*}

namespace SeriesRadii

open OAI.NumberTheory.RankCircuits.EC

/-- A series with geometrically bounded coefficients is the expansion at the origin of its sum,
for the usual absolute value of `ℂ`. -/
theorem hasSeriesAt_of_bound [Finite σ] {f : MvPowerSeries σ ℂ} {C R : ℝ} (hR : 0 < R)
    (h : ∀ n, ‖coeff n f‖ ≤ C * R ^ Finsupp.degree n) :
    (World.inf (RingEquiv.refl ℂ)).HasSeriesAt ((World.inf (RingEquiv.refl ℂ)).sum f) 0 f := by
  have hb : (World.inf (RingEquiv.refl ℂ)).CoeffBound (fun _ => R⁻¹) f C := by
    intro n
    rw [World.monomialValue_const, World.v_inf, RingEquiv.refl_apply, inv_pow]
    exact (mul_inv_le_iff₀ (pow_pos hR _)).mpr (h n)
  exact hb.converges.hasSeries.hasSeriesAt_zero fun _ => inv_pos.mpr hR

/-- The coefficients of a series that represents a function near a point, for the usual absolute
value of `ℂ`, are geometrically bounded. -/
theorem bound_of_hasSeriesAt {f : MvPowerSeries σ ℂ} {g : (σ → ℂ) → ℂ} {x : σ → ℂ}
    (h : (World.inf (RingEquiv.refl ℂ)).HasSeriesAt g x f) :
    ∃ C R : ℝ, 0 < R ∧ ∀ n, ‖coeff n f‖ ≤ C * R ^ Finsupp.degree n := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨B, hB⟩ := h.converges.coeffBound (s := fun _ => a / 2) (fun _ => (half_pos ha).le)
    fun _ => half_lt_self ha
  refine ⟨B, (a / 2)⁻¹, inv_pos.mpr (half_pos ha), fun n => ?_⟩
  have hn := hB n
  rw [World.monomialValue_const, World.v_inf, RingEquiv.refl_apply] at hn
  rw [inv_pow]
  exact (le_mul_inv_iff₀ (pow_pos (half_pos ha) _)).mpr hn

end SeriesRadii

/-- A convergent series with nonzero constant term has a convergent inverse. -/
theorem IsConvergent.inv [Finite σ] {f : MvPowerSeries σ ℂ} (hf : (∃ C R : ℝ, 0 < R ∧ ∀ n,
        ‖MvPowerSeries.coeff n f‖ ≤ C * R ^ Finsupp.degree n))
    (h0 : constantCoeff f ≠ 0) : (∃ C R : ℝ, 0 < R ∧ ∀ n,
        ‖MvPowerSeries.coeff n (f⁻¹)‖ ≤ C * R ^ Finsupp.degree n) := by
  obtain ⟨C, R, hR, h⟩ := hf
  have hs := SeriesRadii.hasSeriesAt_of_bound hR h
  exact SeriesRadii.bound_of_hasSeriesAt (hs.inv (hs.constantCoeff ▸ h0))

/-- Absolute convergence throughout a polydisk of positive radius. -/
theorem IsConvergent.summable [Fintype σ] {f : MvPowerSeries σ ℂ} (hf : (∃ C R : ℝ, 0 < R ∧ ∀ n,
        ‖MvPowerSeries.coeff n f‖ ≤ C * R ^ Finsupp.degree n)) :
    ∃ r > 0, ∀ w : σ → ℂ, (∀ i, ‖w i‖ < r) →
      Summable fun n : σ →₀ ℕ => ‖coeff n f‖ * ∏ i, ‖w i‖ ^ n i := by
  obtain ⟨C, R, hR, h⟩ := hf
  refine ⟨R⁻¹ / 2, half_pos (inv_pos.mpr hR), fun w hw => ?_⟩
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((OAI.NumberTheory.RankCircuits.EC.World.summable_pow_degree (ι := σ) (a := 1 / 2)
      (by norm_num) (by norm_num)).mul_left C)
  calc ‖coeff n f‖ * ∏ i, ‖w i‖ ^ n i
      ≤ (C * R ^ n.degree) * ∏ i, (R⁻¹ / 2) ^ n i :=
        mul_le_mul (h n)
          (Finset.prod_le_prod₀ (fun _ _ => by positivity)
            fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hw i).le _)
          (by positivity) ((norm_nonneg _).trans (h n))
    _ = C * (1 / 2) ^ n.degree := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_assoc, ← mul_pow]
        congr 2
        field_simp

end SectionConjecture.LogBound.Analytic

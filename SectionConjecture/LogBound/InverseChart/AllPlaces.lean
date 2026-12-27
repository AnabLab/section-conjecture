import SectionConjecture.LogBound.MovingGates.RadialDifferential

/-!
# Regular entries at all places

Trperiod 779–815. Integrality handles the finite places. At a
complex embedding differentiation costs at most the total degree.
This also covers the torus entries with nonzero clearing weight.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

open MvPowerSeries Real OAI.NumberTheory.Transcendence Arith PeriodBounds
open MovingGates.Radial

variable {F J : Type} [Field F] [NumberField F] (φ : F →+* qbar)
  {f : MvPowerSeries J F} {L : ℝ}

private theorem all_places (hi : ∀ d, d ≠ 0 → IsIntegral ℤ (coeff d f))
    (hc : ∀ (e : F →ₐ[ℚ] ℂ) (d : J →₀ ℕ), 0 < d.degree →
      ‖e (coeff d f)‖ ≤ exp (L * d.degree))
    (v : Emb qbar) (d : J →₀ ℕ) (hd : 0 < d.degree) :
    v.abv (φ (coeff d f)) ≤ exp (v.arch (L * d.degree)) := by
  by_cases hv : v.base = none
  · rw [Emb.arch, ite_eq_left hv]
    rcases v with ⟨b, e⟩
    change b = none at hv
    subst b
    exact hc ((show qbar →+* ℂ from e).comp φ).toRatAlgHom d hd
  · rw [Emb.arch, ite_eq_right hv, exp_zero]
    have hd' : d ≠ 0 := fun he => (ne_of_gt hd) (he ▸ map_zero _)
    exact (Emb.isIntegral_iff _).mp ((hi d hd').map φ.toIntAlgHom) v hv

private theorem factor (v : Emb qbar) (d : J →₀ ℕ) (i : J) :
    v.abv ((d i : qbar) + 1) ≤ exp (v.arch ((d.degree : ℝ) + 1)) := by
  rw [← Nat.cast_add_one]
  by_cases hv : v.base = none
  · rw [Emb.arch, ite_eq_left hv]
    rcases v with ⟨b, e⟩
    change b = none at hv
    subst b
    change ‖(show qbar →+* ℂ from e) ((d i + 1 : ℕ) : qbar)‖ ≤ _
    rw [map_natCast, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    have hh : (d i : ℝ) ≤ d.degree := by exact_mod_cast Finsupp.le_degree i d
    linarith only [hh, add_one_le_exp ((d.degree : ℝ) + 1)]
  · rw [Emb.arch, ite_eq_right hv, exp_zero]
    exact (Emb.isIntegral_iff _).mp (isIntegral_natCast _) v hv

/-- Regular entries satisfy the input bound for either clearing weight. -/
theorem bounded (w : ℕ) (hi : ∀ d, d ≠ 0 → IsIntegral ℤ (coeff d f))
    (hc : ∀ (e : F →ₐ[ℚ] ℂ) (d : J →₀ ℕ), 0 < d.degree →
      ‖e (coeff d f)‖ ≤ exp (L * d.degree)) :
    Ground.Bounded φ w f (L + 1) := by
  unfold Ground.Bounded
  split
  · intro v d hd
    refine (all_places φ hi hc v d hd).trans (exp_le_exp.mpr (v.arch_mono ?_))
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  intro v i d
  have h := all_places φ hi hc v (d + Finsupp.single i 1) (by simp)
  rw [map_add, Finsupp.degree_single, Nat.cast_add, Nat.cast_one] at h
  rw [coeff_pderiv, map_mul, map_add, map_natCast, map_one, map_mul, add_mul, one_mul,
    Emb.arch_add, exp_add]
  exact mul_le_mul h (factor v d i) (v.abv.nonneg _) (exp_pos _).le

end SectionConjecture.LogBound.InverseChart

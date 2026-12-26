import SectionConjecture.LogBound.InverseChart.ComplexGrowth
import SectionConjecture.LogBound.RegularForms.Scaled

/-!
# Complex estimates for all partial derivatives

Trperiod 779–815. Remove the square of the scale while applying
the regular-function estimate. Absorb that fixed factor and the
finitely many constant coefficients in a common exponential bound.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RegularForms

open InverseChart MvPowerSeries Real

variable {F J ι : Type} [Field F] [NumberField F] [Finite ι]

theorem extend_growth (g : ι → MvPowerSeries J F) {a : F} (ha : a ≠ 0)
    {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ (e : F →ₐ[ℚ] ℂ) (i : ι) (d : J →₀ ℕ), 0 < d.degree →
      ‖e (coeff d (a⁻¹ • g i))‖ ≤ exp (L * d.degree)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (e : F →ₐ[ℚ] ℂ) (i : ι) (d : J →₀ ℕ),
      ‖e (coeff d (g i))‖ ≤ exp (B * (d.degree + 1)) := by
  let H := fun t : (F →ₐ[ℚ] ℂ) × ι => max ‖t.1 a‖ ‖t.1 (coeff 0 (g t.2))‖
  obtain ⟨B, hB⟩ := Finite.exists_le H
  have hB' := le_max_left B 0
  refine ⟨max B 0 + L, by positivity, fun e i d => ?_⟩
  have hb : H (e, i) ≤ exp (max B 0) :=
    (hB (e, i)).trans (hB'.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  by_cases hd : d = 0
  · rw [hd, map_zero, Nat.cast_zero, zero_add, mul_one]
    exact (le_max_right ..).trans (hb.trans (exp_le_exp.mpr (le_add_of_nonneg_right hL)))
  have hd' := Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff _).not.mpr hd)
  have he : e (coeff d (g i)) = e a * e (coeff d (a⁻¹ • g i)) := by
    rw [← map_mul, map_smul, smul_eq_mul, mul_inv_cancel_left₀ ha]
  rw [he, norm_mul]
  refine (mul_le_mul ((le_max_left ..).trans hb) (h e i d hd') (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add]
  apply exp_le_exp.mpr
  nlinarith [mul_nonneg (le_max_right B 0) (Nat.cast_nonneg (α := ℝ) d.degree)]

variable {k R σ : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [CommRing R] [Algebra k R] [Fintype σ] {q : R →ₐ[k] k} {u : σ → R}
  {b : Parameters q u} {r : ι × b.J → Regular q} (D : ArithmeticChart b r)
  {f : R →ₐ[k] b.Series} (hf : b.IsInverse f) {y : ι → b.Series}
  (hy : ∀ i, f (r i).den * pderiv i.2 (y i.1) = f (r i).num)
  {K : IntermediateField ℚ k} [NumberField K] {m : ℕ}

include D hf hy in
theorem derivative_growth (hm : 0 < m) {g : ι → MvPowerSeries b.J K}
    (hg : ∀ i, MvPowerSeries.map K.val.toRingHom (g i) = scale b.J (m ^ 2 : k) (y i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (e : K →ₐ[ℚ] ℂ) (i : ι) (j : b.J) (d : b.J →₀ ℕ),
      ‖e (coeff d (pderiv j (g i)))‖ ≤ exp (B * (d.degree + 1)) := by
  let h (i : ι × b.J) := pderiv i.2 (g i.1)
  have ha : (m ^ 2 : k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne')
  have he (i : ι × b.J) : MvPowerSeries.map K.val.toRingHom ((m ^ 2 : K)⁻¹ • h i) =
      scale b.J (m ^ 2 : k) (pderiv i.2 (y i.1)) := by
    rw [smul_eq_C_mul, map_mul, map_C, map_inv₀, map_pow, map_natCast]
    unfold h
    rw [← pderiv_map, hg, derivative_scale, ← smul_eq_C_mul, inv_smul_smul₀ ha]
  obtain ⟨L, hL, h'⟩ := D.complex_growth hf (m ^ 2 : k)
    (fun i => (m ^ 2 : K)⁻¹ • h i) fun i => by rw [he, ← map_mul, hy]
  obtain ⟨B, hB, hb⟩ := extend_growth h
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne')) hL h'
  exact ⟨B, hB, fun e i j d => hb e (i, j) d⟩

end SectionConjecture.LogBound.RegularForms

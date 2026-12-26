import SectionConjecture.LogBound.InverseChart.Radius
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponential coefficient bounds on the inverse

Trperiod 779–795. Each term on the fixed polydisk is dominated
by the full absolute sum. The constant term is treated separately.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

open MvPowerSeries Real

variable {k R σ ι : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [Fintype σ] [Finite ι] {q : R →ₐ[k] k} {u : σ → R} {b : Parameters q u}
  {l : ι → Regular q} (v : AbsoluteValue k ℝ) (D : ArithmeticChart b l)
  {f : R →ₐ[k] b.Series} (hf : b.IsInverse f)

include D hf in
theorem ArithmeticChart.growth (a : k) :
    let g := (scale b.J a).comp f
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i, ∀ y : b.Series, g (l i).den * y = g (l i).num →
      ∀ d : b.J →₀ ℕ, 0 < d.degree → v (coeff d y) ≤ exp (L * d.degree) := by
  obtain ⟨r, hr, h⟩ := D.radius v hf a
  refine ⟨max (log r⁻¹) 0, le_max_right .., fun i y hy d hd => ?_⟩
  have hd' : d ≠ 0 := fun he => (ne_of_gt hd) (he ▸ map_zero _)
  have hh := (term_le v hr.le (y - C (l i).centre) d).trans (h i y hy _)
  rw [map_sub, coeff_C_of_ne_zero hd', sub_zero] at hh
  have hb := (le_div_iff₀ (pow_pos hr _)).mpr hh
  refine hb.trans ?_
  conv_lhs => rw [one_div, ← inv_pow, ← exp_log (inv_pos.mpr hr), ← exp_nat_mul]
  rw [mul_comm (max _ _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (le_max_left (log r⁻¹) 0) (Nat.cast_nonneg d.degree))

end SectionConjecture.LogBound.InverseChart

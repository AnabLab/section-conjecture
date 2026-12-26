import SectionConjecture.LogBound.MovingGates.ConstantJet

/-!
# Absolute convergence of the displaced coefficients

Trperiod 808–848. Only the Taylor jet at a contracting place
needs to be prescribed. Absolute convergence there follows
from the p-free denominator estimate on the arc coordinates.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Jet

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds Filter Finset
open scoped Topology

variable {θ : qbar} {v : Emb qbar} {f : PowerSeries qbar} {p : Nat.Primes}
  {b R : ℕ} {a : qbar}

/-- The p-free logarithmic multiplier has norm one at the place. -/
theorem coefficient_bound (hv : v.base = some p) (ha : a ≠ 0)
    (hf : Clears p b (PowerSeries.C a * f)) (n : ℕ) :
    v.abv (PowerSeries.coeff n f) ≤ (v.abv a)⁻¹ := by
  have h := (Emb.isIntegral_iff _).mp (hf n) v (by simp [hv])
  rw [map_mul, map_pow, multiplier_unit hv, one_pow, one_mul,
    PowerSeries.coeff_C_mul, map_mul] at h
  rw [← one_div, le_div_iff₀ (v.abv.pos ha), mul_comm]
  exact h

/-- Absolute convergence at every fixed Taylor order. -/
theorem summable_piece (hv : v.base = some p) (ht : v.abv θ < 1) (ha : a ≠ 0)
    (hf : Clears p b (PowerSeries.C a * f)) (j : ℕ) :
    Summable fun n => ‖piece θ v.cHom f j n‖ := by
  rw [← summable_nat_add_iff j]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_geometric_of_lt_one (v.abv.nonneg θ) ht).mul_right ((v.abv a)⁻¹))
  intro n
  have hc := (Emb.isIntegral_iff _).mp (isIntegral_natCast ((n + j).choose j)) v (by simp [hv])
  rw [piece, v.norm_cHom, term, map_mul, map_mul, map_pow, Nat.add_sub_cancel]
  exact mul_le_mul (mul_le_of_le_one_left (pow_nonneg (v.abv.nonneg _) _) hc)
    (coefficient_bound hv ha hf _) (v.abv.nonneg _) (pow_nonneg (v.abv.nonneg _) _)

/-- A limit of finite Taylor jets gives the absolute sums used in the
Cauchy product argument. -/
theorem constant_of_limit (hv : v.base = some p) (ht : v.abv θ < 1) (ha : a ≠ 0)
    (hf : Clears p b (PowerSeries.C a * f)) {y : completedAt v.base}
    (hy : ∀ j < R, Tendsto (fun n => v.cHom (partialSum θ f j n)) atTop
      (𝓝 (if j = 0 then y else 0))) :
    Constant θ v.cHom R f y := by
  intro j hj
  have h := summable_piece hv ht ha hf j
  have he := h.of_norm.hasSum
  refine ⟨?_, h⟩
  have hl : Tendsto (fun n => ∑ i ∈ range n, piece θ v.cHom f j i) atTop
      (𝓝 (if j = 0 then y else 0)) := by
    simpa only [partialSum, map_sum, piece] using hy j hj
  rwa [← tendsto_nhds_unique he.tendsto_sum_nat hl]

end
end SectionConjecture.LogBound.MovingGates.Radial.Jet

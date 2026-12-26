import SectionConjecture.LogBound.LocalSeries.OnDisk

/-!
# Convergence strictly inside a disk

Trperiod 779–855. Bound the terms of the monomial sum by a geometric
sequence in total degree. The estimate is uniform in the function
once the radius and coefficient bound are fixed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSeries

open InverseChart MvPowerSeries Filter Topology OAI.NumberTheory.Transcendence.PolyAction

variable {k K J : Type} [Field k] [NormedField K] [Fintype J]
  {ψ : k →+* K} {r B : ℝ} {f : MvPowerSeries J k} {x : J → K}

theorem OnDisk.estimate (h : OnDisk ψ r B f) (hr : 0 < r) (d : J →₀ ℕ) :
    ‖ψ (coeff d f) * monoEval d x‖ ≤ B * (‖x‖ / r) ^ d.degree := by
  rw [norm_mul, div_pow]
  refine (mul_le_mul_of_nonneg_left (mono_le d) (norm_nonneg _)).trans ?_
  have h' := (le_div_iff₀ (pow_pos hr _)).mpr (h d)
  refine (mul_le_mul_of_nonneg_right h' (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
  ring

variable [IsUltrametricDist K] [CompleteSpace K]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem geometric (hx : ‖x‖ < r) (B : ℝ) :
    Tendsto (fun d : J →₀ ℕ => B * (‖x‖ / r) ^ d.degree) cofinite (𝓝 0) := by
  have hr := (norm_nonneg _).trans_lt hx
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg _) hr.le)
    ((div_lt_one hr).mpr hx)
  simpa only [mul_zero, Function.comp_apply] using (h.comp (InverseChart.degree_atTop (J := J))).const_mul B

theorem OnDisk.converges (h : OnDisk ψ r B f) (hx : ‖x‖ < r) :
    ∃ z, Evaluates ψ x f z := by
  have hs : Summable fun d => ψ (coeff d f) * monoEval d x := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
    exact squeeze_zero_norm (h.estimate ((norm_nonneg _).trans_lt hx)) (geometric hx B)
  exact ⟨_, hs.hasSum⟩

end SectionConjecture.LogBound.LocalSeries

import SectionConjecture.LogBound.LocalSeries.DiskGerm

/-!
# Vanishing of the nonlinear part after division

Trperiod 779–855. For factorial multiples converging to the origin
the parameters divided by the factorial stay bounded. Every series
of order at least two therefore gives zero in the logarithm limit.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSeries

open InverseChart MvPowerSeries Filter Topology IsUltrametricDist
open OAI.NumberTheory.Transcendence.PolyAction

variable {k K J : Type} [Field k] [NormedField K] [IsUltrametricDist K] [Fintype J]
  {ψ : k →+* K} {r B : ℝ} {f : MvPowerSeries J k}

theorem OnDisk.quadratic (h : OnDisk ψ r B f) (h₀ : constantCoeff f = 0)
    (h₁ : ∀ i, coeff (Finsupp.single i 1) f = 0)
    {x : J → K} {y : K} (hx : ‖x‖ < r) (he : Evaluates ψ x f y) :
    ‖y‖ ≤ B * (‖x‖ / r) ^ 2 := by
  have hr := (norm_nonneg _).trans_lt hx
  have hb := h.nonneg
  have hnn : 0 ≤ B * (‖x‖ / r) ^ 2 := by positivity
  have ht : Tendsto (fun s : Finset (J →₀ ℕ) =>
      ∑ d ∈ s, ψ (coeff d f) * monoEval d x) atTop (𝓝 y) := he
  apply le_of_tendsto ht.norm
  refine Eventually.of_forall fun s => norm_sum_le_of_forall_le_of_nonneg hnn fun d _ => ?_
  by_cases hd : 2 ≤ d.degree
  · exact (h.estimate hr d).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (div_nonneg (norm_nonneg _) hr.le) ((div_lt_one hr).mpr hx).le hd) hb)
  have hz : coeff d f = 0 := by
    rcases show d.degree = 0 ∨ d.degree = 1 by omega with h' | h'
    · rw [(Finsupp.degree_eq_zero_iff d).mp h', coeff_zero_eq_constantCoeff_apply, h₀]
    · obtain ⟨i, rfl⟩ : d ∈ Set.range fun i => Finsupp.single i 1 := by
        rw [Finsupp.range_single_one]; exact h'
      exact h₁ i
  rwa [hz, map_zero, zero_mul, norm_zero]

theorem divided_limit (h : f ∈ convergent ψ J) (h₀ : constantCoeff f = 0)
    (h₁ : ∀ i, coeff (Finsupp.single i 1) f = 0)
    {I : Type} {l : Filter I} {x : I → J → K} {y t : I → K}
    (hx : Tendsto x l (𝓝 0)) {z : J → K}
    (ht : Tendsto (fun n j => x n j / t n) l (𝓝 z))
    (he : ∀ᶠ n in l, Evaluates ψ (x n) f (y n)) :
    Tendsto (fun n => y n / t n) l (𝓝 0) := by
  obtain ⟨r, hr, B, hB⟩ := h
  have hs : Tendsto (fun n => B * (‖x n‖ / r) * (‖fun j => x n j / t n‖ / r)) l (𝓝 0) := by
    simpa using ((hx.norm.div_const r).const_mul B).mul (ht.norm.div_const r)
  apply squeeze_zero_norm' _ hs
  filter_upwards [he, hx.norm.eventually (gt_mem_nhds (by simpa using hr))] with n hn hn'
  have heq : (fun j => x n j / t n) = (t n)⁻¹ • x n := by ext j; simp [div_eq_mul_inv, mul_comm]
  rw [norm_div, heq, norm_smul, norm_inv]
  refine (div_le_div_of_nonneg_right (hB.quadratic h₀ h₁ hn' hn) (norm_nonneg _)).trans_eq ?_
  ring

end SectionConjecture.LogBound.LocalSeries

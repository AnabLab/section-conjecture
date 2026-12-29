import SectionConjecture.LogBound.MarkedCharts.SeedOrders

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.SeedFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds

variable {S Λ : Type} [Fintype S] {W : S → Hall} (F : SeedFamily W Λ)

/-- The actual product level costs only a logarithm even on the
clock axis, where no factor for the marked point is available. -/
theorem clock_order (N bottom : ℕ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ k : ℝ, 1 ≤ k →
      let top := bottom + ⌈(N : ℝ) * Real.log k⌉₊
      Real.log ((F.orderUpTo top).val : ℝ) ≤ a * (1 + Real.log k) := by
  let C := (∑ j, (Fintype.card (F.frames j).I : ℝ) ^ 2) * Real.log 2
  have hC : 0 ≤ C :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.log_nonneg (by norm_num))
  refine ⟨((bottom : ℝ) + 1 + N) * C, mul_nonneg (by positivity) hC, ?_⟩
  intro k hk top
  have hlog : 0 ≤ Real.log k := Real.log_nonneg hk
  have hceil : (⌈(N : ℝ) * Real.log k⌉₊ : ℝ) ≤ (N : ℝ) * Real.log k + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have htop : (top : ℝ) ≤ ((bottom : ℝ) + 1 + N) * (1 + Real.log k) := by
    simp only [top, Nat.cast_add]
    have hb : 0 ≤ ((bottom : ℝ) + 1) * Real.log k := mul_nonneg (by positivity) hlog
    linarith only [hceil, hb, Nat.cast_nonneg (α := ℝ) N]
  refine (F.log_orderUpTo_le top).trans ?_
  rw [mul_assoc (top : ℝ), mul_right_comm ((bottom : ℝ) + 1 + N) C]
  exact mul_le_mul_of_nonneg_right htop hC

end SectionConjecture.LogBound.MarkedCharts.SeedFamily

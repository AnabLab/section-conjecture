import SectionConjecture.LogBound.MarkedCharts.SeedOrders
import SectionConjecture.LogBound.PriceBounds.Rates

/-!
# One height charge for all permitted frame levels

Trmark 189–219. Each bin of a fitted plan has length at most
the seat count times log k. Include the fixed starting levels too.
The charge is independent of the number of occurrences and plans.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.SeedFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Scales

variable {S Λ : Type} [Fintype S] {W : S → Hall} (F : SeedFamily W Λ)

/-- Choose the height coefficient before the scale. The same top
covers the fixed loss of precision added to every level satisfying
the seat bound at this scale. -/
theorem order_height (B : Band) (N bottom : ℕ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ k : ℝ, 1 ≤ k →
      let top := bottom + ⌈(N : ℝ) * Real.log k⌉₊
      (∀ n v : ℕ, v ≤ bottom → (n : ℝ) ≤ (N : ℝ) * Real.log k → n + v ≤ top) ∧
      ∀ H : ℝ, PriceBounds.ordinary B k ≤ H →
        Real.log ((F.orderUpTo top).val : ℝ) ≤ a * H := by
  set ε : ℝ := 6 * B.upper with hε
  have hε0 : 0 < ε := by
    have := B.gamma.1
    rw [hε]
    unfold Band.upper
    positivity
  set C : ℝ := (∑ i, (Fintype.card (F.frames i).I : ℝ) ^ 2) * Real.log 2 with hC
  have hC0 : 0 ≤ C :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.log_nonneg (by norm_num))
  refine ⟨((bottom : ℝ) + 1 + (N : ℝ) / ε) * C, by positivity, fun k hk => ?_⟩
  intro top
  have hlog : 0 ≤ Real.log k := Real.log_nonneg hk
  refine ⟨fun n v hv hn => ?_, fun H hH => ?_⟩
  · have hc : n ≤ ⌈(N : ℝ) * Real.log k⌉₊ := by
      exact_mod_cast hn.trans (Nat.le_ceil _)
    change n + v ≤ bottom + ⌈(N : ℝ) * Real.log k⌉₊
    omega
  · have hH1 : 1 ≤ H := (PriceBounds.ordinary_one B hk).trans hH
    -- the logarithm of the scale is paid by the ordinary rate
    have hk' : Real.log k ≤ H / ε := by
      refine (Real.log_le_rpow_div (by linarith) hε0).trans ?_
      exact div_le_div_of_nonneg_right hH hε0.le
    have hceil : (⌈(N : ℝ) * Real.log k⌉₊ : ℝ) < (N : ℝ) * Real.log k + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have htop : (top : ℝ) ≤ ((bottom : ℝ) + 1 + (N : ℝ) / ε) * H := by
      have hN : (N : ℝ) * Real.log k ≤ (N : ℝ) / ε * H := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg _)
      have hb : (bottom : ℝ) + 1 ≤ ((bottom : ℝ) + 1) * H :=
        le_mul_of_one_le_right (by positivity) hH1
      have : (top : ℝ) = bottom + (⌈(N : ℝ) * Real.log k⌉₊ : ℝ) := by
        simp only [top, Nat.cast_add]
      rw [this]
      nlinarith
    calc Real.log ((F.orderUpTo top).val : ℝ)
        ≤ (top : ℝ) * (∑ i, (Fintype.card (F.frames i).I : ℝ) ^ 2) * Real.log 2 :=
          F.log_orderUpTo_le top
      _ = (top : ℝ) * C := by rw [hC]; ring
      _ ≤ (((bottom : ℝ) + 1 + (N : ℝ) / ε) * H) * C := mul_le_mul_of_nonneg_right htop hC0
      _ = ((bottom : ℝ) + 1 + (N : ℝ) / ε) * C * H := by ring

end SectionConjecture.LogBound.MarkedCharts.SeedFamily

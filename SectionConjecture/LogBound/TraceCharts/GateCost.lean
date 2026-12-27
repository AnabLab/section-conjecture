import SectionConjecture.LogBound.TraceCharts.StepCost
import SectionConjecture.LogBound.TraceCharts.VertexGates
import SectionConjecture.LogBound.TraceCharts.WeightBound

/-!
# Cost of a moving gate on the larger open set

Trmark 465–483. Keeping the scale and level fixed, all dependence
on the regular frame functions and the algebraic coefficients
goes into a single additive constant in the logarithm. The orders
are chosen afterwards. The separate line bound records the cusp
depth and the size of the period domain.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open MarkedCharts
open Real (exp log)

variable {S : Bottom} (M : MarkedChart S) {A L K B C k : ℝ}

/-- The frame offset is independent of the embedding, jet orders
and length of the route. -/
theorem vertexRate_le_exp (hB : 0 ≤ B) :
    ∃ T ≥ (0 : ℝ), ∀ (τ : qbar →+* ℂ) (d m l : ℕ) {E : ℝ}, 1 ≤ 2 * E →
      8 * vertexRate M τ d m B E ^ (3 * l) ≤
        exp (log 8 + 3 * l * (T + (d + m : ℝ) * (6 + 2 * log (2 * E)))) := by
  obtain ⟨W, hW, hw⟩ := uniform_frameWeight M.frame.kit
  refine ⟨2 * log (1 + W * B), mul_nonneg (by norm_num)
    (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hW hB))), ?_⟩
  intro τ d m l E hE
  let w := max (frameWeight S.C M.F τ M.frame.kit.F) (frameWeight S.C M.F τ M.frame.kit.F')
  have hw₀ : 0 ≤ w := le_max_of_le_left (frameWeight_nonneg τ _)
  have hs := stepBound_le_exp d m hw₀ hB hE
  have hlog : log (1 + w * B) ≤ log (1 + W * B) :=
    Real.log_le_log (by positivity) (by gcongr; exact hw τ)
  have hr : vertexRate M τ d m B E ≤
      exp (2 * log (1 + W * B) + (d + m : ℝ) * (6 + 2 * log (2 * E))) :=
    hs.trans (Real.exp_le_exp.mpr (by gcongr))
  have hn : 0 ≤ vertexRate M τ d m B E := zero_le_one.trans (le_max_left ..)
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (pow_le_pow_left₀ hn hr (3 * l)).trans_eq ?_
  rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat]

/-- With cusp depth at most Ck and L at most k the logarithmic
step cost, apart from the fixed frame offset, is linear in k. -/
theorem line_cost (hA : 1 ≤ A) (hL : 0 ≤ L) (hk : 2 ≤ k) (hl : L ≤ k)
    (hC : 0 ≤ C) (hK : K ≤ C * k) :
    6 + 2 * log (2 * vertexBound A L K) ≤ (6 + 6 * (A + C + 1)) * k := by
  have h₀ : 0 ≤ k := by linarith
  have hl' : log (2 * vertexBound A L K) ≤ (A + C + 1) * (1 + L + k) :=
    le_trans (Real.log_le_log (by unfold vertexBound; positivity)
      (by unfold vertexBound; gcongr)) (log_vertexBound hA hL h₀ hC)
  nlinarith [mul_le_mul_of_nonneg_left (show 1 + L + k ≤ 3 * k by linarith)
    (show 0 ≤ A + C + 1 by linarith)]

end SectionConjecture.LogBound.TraceCharts

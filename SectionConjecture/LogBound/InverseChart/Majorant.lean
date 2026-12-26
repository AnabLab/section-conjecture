import SectionConjecture.LogBound.InverseChart.PolynomialMass
import SectionConjecture.LogBound.InverseChart.System

/-!
# Bounding a solution of the quadratic implicit system

Trperiod 779–795. If the parameter mass is at most δ² and the
fixed coefficient sum times δ is at most one, the truncated
absolute sums of all unknowns stay at most δ.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart.System

noncomputable section

open MvPowerSeries Finset

variable {k J σ : Type} [Field k] [Fintype J] [Fintype σ]
  (v : AbsoluteValue k ℝ) (S : System k J σ)

/-- Total cost of the fixed coefficients in one equation. -/
def cost (i : σ) : ℝ :=
  (∑ j, v (S.L i j)) + ∑ e, total v (S.P i e)

variable {S} {x : J → MvPowerSeries J k} {y : σ → MvPowerSeries J k}
  {r δ : ℝ}

theorem Solves.majorant (h : S.Solves x y) (h₀ : ∀ i, constantCoeff (y i) = 0)
    (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (hx : ∀ n j, mass v r n (x j) ≤ δ ^ 2)
    (hc : ∀ i, cost v S i * δ ≤ 1) (n : ℕ) (i : σ) : mass v r n (y i) ≤ δ := by
  induction n generalizing i with
  | zero => rw [mass_zero v (h₀ i)]; exact hδ
  | succ n ih =>
    refine le_trans (b := cost v S i * δ ^ 2) ?_ ?_
    · rw [h i, cost, add_mul, sum_mul, sum_mul]
      refine le_trans (mass_add v hr _ _ _) (add_le_add ?_ ?_)
      · refine le_trans (mass_sum v hr _ _ _) (sum_le_sum fun j _ => ?_)
        rw [mass_smul]
        exact mul_le_mul_of_nonneg_left (hx _ _) (v.nonneg _)
      · refine le_trans (mass_sum v hr _ _ _) (sum_le_sum fun e _ => ?_)
        refine le_trans (mass_step v hr n _ (h₀ _) (h₀ _)) ?_
        rw [sq]
        exact mul_le_mul (mass_aeval v hr (fun j => (ih j).trans hd) _)
          (mul_le_mul (ih _) (ih _) (mass_nonneg v hr _ _) hδ)
          (mul_nonneg (mass_nonneg v hr _ _) (mass_nonneg v hr _ _)) (total_nonneg _ _)
    · rw [sq, ← mul_assoc]
      exact mul_le_of_le_one_left hδ (hc i)

end
end SectionConjecture.LogBound.InverseChart.System

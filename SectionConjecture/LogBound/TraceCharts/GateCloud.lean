import SectionConjecture.LogBound.PriceBounds.OrderCost
import SectionConjecture.LogBound.TraceCharts.GateCost

/-!
# The moving gate on the trace scale

Trmark 465–483. The multiplier of the signal depends on the
fixed depth and order factors and the length of the route. The
cutoff in the cloud can depend on the scale, the level and the
frame. It works simultaneously for all replicas.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open Filter MarkedCharts PriceRows
open Real (exp log)

variable {S : Bottom} (M : MarkedChart S) {A L K B C k V : ℝ}

/-- The allowance for a route of length l, with order sum at most
V times the sum of the two replica cutoffs. -/
noncomputable def movingRate (A C V : ℝ) (l : ℕ) :=
  1 + 3 * (3 * l * V * (6 + 6 * (A + C + 1)))

theorem movingRate_one (hA : 1 ≤ A) (hC : 0 ≤ C) (hV : 0 ≤ V) (l : ℕ) :
    1 ≤ movingRate A C V l := by
  unfold movingRate
  exact le_add_of_nonneg_right (by positivity)

/-- The allowance holds for the two directions, with the same
frame constant as in the bound on all sampled markings. -/
theorem vertexRate_cloud (hB : 0 ≤ B) (hA : 1 ≤ A) (hL : 0 ≤ L)
    (hk : 2 ≤ k) (hl : L ≤ k) (hC : 0 ≤ C) (hK : 0 ≤ K) (hK' : K ≤ C * k)
    (hV : 0 ≤ V) (l : ℕ) :
    ∀ᶠ b in atTop, ∀ j {D T G : ℝ}, PriceBounds.Orders k b j D T G → G ≤ k ^ 8 →
      ∀ (τ : qbar →+* ℂ) (d m : ℕ), (d + m : ℝ) ≤ V * (D + T) →
        8 * vertexRate M τ d m B (vertexBound A L K) ^ (3 * l) ≤
          exp (movingRate A C V l * (units hk b j).R / (units hk b j).lam) := by
  obtain ⟨F, -, hF⟩ := vertexRate_le_exp M hB
  have he : 1 ≤ 2 * vertexBound A L K := by linarith [vertexBound_one hA hL hK]
  filter_upwards [PriceBounds.gate_cost hk (log 8 + 3 * l * F)] with b hb
  intro j D T G o hG τ d m hd
  refine (hF τ d m l he).trans (Real.exp_le_exp.mpr ?_)
  let P := 3 * l * V * (6 + 6 * (A + C + 1))
  have hP : 0 ≤ P := by unfold P; positivity
  have h₁ := line_cost hA hL hk hl hC hK'
  have h₂ : (d + m : ℝ) * (6 + 2 * log (2 * vertexBound A L K)) ≤
      V * (D + T) * ((6 + 6 * (A + C + 1)) * k) :=
    mul_le_mul hd h₁ (by have := Real.log_nonneg he; positivity)
      ((by positivity : (0 : ℝ) ≤ d + (m : ℝ)).trans hd)
  calc
    _ ≤ log 8 + 3 * l * (F + V * (D + T) * ((6 + 6 * (A + C + 1)) * k)) := by gcongr
    _ = log 8 + 3 * l * F + (D + T) * (P * k) := by unfold P; ring
    _ ≤ _ := hb j o hG hP

end SectionConjecture.LogBound.TraceCharts

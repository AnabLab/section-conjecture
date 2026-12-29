import SectionConjecture.LogBound.MarkedCatalogue.PricedRows
import SectionConjecture.LogBound.MarkedCatalogue.GridGates

set_option autoImplicit false

namespace SectionConjecture.LogBound.GatedTrees.Pair

variable {C K ζ : ℝ} {hC : 0 < C} {α : Type} (P : Pair α hC K ζ)

/-- Bound the aligned radius by the score ceiling and one rounding step. -/
theorem aligned_radius {p : ℕ} [Fact p.Prime] {R δ H ε : ℝ}
    (hR : 0 < R) (hd : 0 < δ) (step : δ ≤ ε * R)
    (cost : P.scoreBound ≤ H) (i : Bool) :
    |PriceRows.align p δ (P.radius R i)| ≤ R * (H + ε) := by
  have h := (P.row_format.choose_spec R hR i).2.2 (.inr false)
  rw [FullRows.canonicalScore_fill₁] at h
  have hH : |P.radius R i| ≤ R * H := h.trans (mul_le_mul_of_nonneg_left cost hR.le)
  refine (PriceRows.align_le hd hH).trans ?_
  rw [mul_add, mul_comm R ε]
  exact add_le_add_right step _

end SectionConjecture.LogBound.GatedTrees.Pair

import SectionConjecture.LogBound.RowMean.Good
import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Delta

/-!
# From the actual growth budget to a single numerical rate

Equations (23.1) and (23.2). Normalize the fixed offsets once
and every slope by its own depth. The factor A is kept outside
the estimate so the two places can use different A.
-/

namespace SectionConjecture.LogBound.RowTests

noncomputable section

open OAI.NumberTheory.Transcendence
open VolumeComparison MeasureTheory
open Filter Topology
open SectionConjecture.LogBound.Volume

open Schanuel.ThermalPrice PeriodBounds PeriodBounds.ExactCosts Arith
open VolumeComparison.Puiseux
open scoped EmbeddingLaw


variable {J K : Type} [Fintype J] [Field K] [NumberField K]
  {e : J → ℕ+} {s : GrowthBudget K e} {d : Level} {N q A : ℝ} {S : J → ℝ}

/-- An upper bound before multiplying by the format constant. -/
structure Cap (s : GrowthBudget K e) (d : Level) (N : ℝ) (S : J → ℝ) (q : ℝ) : Prop where
  card : (Fintype.card J : ℝ) ≤ N
  depth : ∀ j, 0 < S j
  step : 1 / d.k ≤ q
  offset : d.lam * s.offset ≤ q * d.R
  slope : ∀ j, s.slope j + 1 ≤ q * S j

/-- The cap bounds the rate also for an empty set of variables. -/
theorem Cap.rate_le (h : Cap s d N S q) (ha : 0 ≤ A) :
    s.rate d N S A ≤ invoice N * (2 + N) * (A * q) := by
  have hn := h.card
  have hq := (one_div_pos.mpr d.k_pos).le.trans h.step
  have hc : ∑ j, (s.slope j + 1) / S j ≤ N * q := calc
    _ ≤ ∑ _j : J, q := Finset.sum_le_sum fun j _ => (div_le_iff₀ (h.depth j)).2 (h.slope j)
    _ = (Fintype.card J : ℝ) * q := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hn hq
  have hb := (div_le_iff₀ d.R_pos).2 h.offset
  rw [GrowthBudget.rate, s.delta_eq]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add h.step (add_le_add hb hc)) ha) (invoice_pos N).le) ?_
  exact le_of_eq (by ring)

end
end SectionConjecture.LogBound.RowTests

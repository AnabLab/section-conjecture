import SectionConjecture.LogBound.PriceRows.Block
import SectionConjecture.LogBound.RowTests.Estimates

/-!
# The original allowance at each alternative

Equations (23.1)–(23.3). The charge uses the original
format constant, number of marks and growth budget.
-/

namespace SectionConjecture.LogBound.PriceRows

noncomputable section

open MeasureTheory ProbabilityTheory Filter JointPlan RowLaws
open OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts Arith VolumeComparison
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open Flags.PhaseTests

open Puiseux Schanuel.Presentation Volume RowMean Schanuel.ThermalPrice

open RowTests RowCost Scales
attribute [local instance] Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited

variable {k : ℝ} {hk : 2 ≤ k} {b j : ℕ} (a : Suite hk b j)
  {B : Band} {δ C D L A : ℝ} {x : Input B k δ}

/-- The cap on the actual growth budget and its numerical
allowance. D represents only the fixed part of the loss.
A cap is imposed before taking the mean over labels. -/
def Suite.Limit (D Q budget : ℝ) : Prop :=
  ∃ q G : ℝ, Cap a.s (units hk b j) a.N a.S q ∧ q ≤ G * Q ∧
    D * (5 * a.Z) * (invoice a.N * (2 + a.N)) * G ≤ budget

/-- The common allowance for one cloud row. -/
theorem Suite.common (h : a.Limit D (RowTests.base x) (RowTests.factor B k δ C))
    (hA : 0 ≤ A) (ha : A ≤ k ^ x.a) (hD : 0 ≤ D) (hL : L ≤ D * density x .common) :
    RowTests.Estimate x C L (a.allowance A) := by
  obtain ⟨q, G, hc, hq, hg⟩ := h
  exact RowTests.Estimate.common (by linarith) hc hA ha (zero_le_one.trans a.one) hD hL hq hg

/-- The arc allowance for the complex channel. No power of
the receiver charge or inverse sheet probability enters. -/
theorem Suite.arc (h : a.Limit D (RowCost.arch B k x.a x.s) (RowTests.factor B k δ C))
    (hD : 0 ≤ D) (hL : L ≤ D) : RowTests.Estimate x C L (a.allowance 1) := by
  obtain ⟨q, G, hc, hq, hg⟩ := h
  exact RowTests.Estimate.complex (by linarith) hc (zero_le_one.trans a.one) hD hL hq hg

end
end SectionConjecture.LogBound.PriceRows

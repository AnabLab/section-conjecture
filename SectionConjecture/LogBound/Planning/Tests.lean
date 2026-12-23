import SectionConjecture.LogBound.Construction.Arithmetic
import SectionConjecture.LogBound.RowTests.Parts
import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.SmallMean

/-!
# Row tests on the unselected experiment

Equations (23.1)–(23.3), Lemma 22.4 (`lem:fixed5`)
and §23.8. Each test keeps its actual marginal and exact
observation. The arithmetic estimate is almost everywhere.
Specialization on a retained sample must be pointwise.
-/

namespace SectionConjecture.LogBound.Planning

noncomputable section

open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence.VolumeComparison
open Sampling Construction Flags
attribute [local instance] Model.space Model.prob Model.aux Model.markov

attribute [local instance] Price.meas Price.prob

variable {B : Model} {n j b : ℕ} {band : Scales.Band} {k u C : ℝ}

/-- On the original marginal first obtain a bound for the
nonnegative error. The record estimate uses the loss of this
specific marginal and the threshold of this test. -/
def Bounded (c : Price B b) (band : Scales.Band) (k u C : ℝ) : Prop :=
  ∃ (x : RowCost.Input band k u) (q : ℝ),
    Fund c.μ c.error q ∧ RowTests.Estimate x C c.loss (c.factor * q)

/-- The numerical estimate is applied at the actual exponent
pair, without moving the expectation through a maximum. -/
theorem Bounded.le {c : Price B b} (h : Bounded c band k u C)
    (hk : 1 ≤ k) (hc : 0 ≤ C) {y : ℝ} (hy : ∀ x : RowCost.Input band k u,
      RowCost.amount x C ≤ y) : c.bound ≤ y := by
  obtain ⟨x, q, hf, hx⟩ := h
  calc
    _ ≤ c.factor * (c.loss * q) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hf.mean c.nonneg) c.scale
    _ = c.loss * (c.factor * q) := by ring
    _ ≤ _ := (hx.le hk hc (mul_nonneg c.scale hf.nonneg)).trans (hy x)

/-- The prescribed bad set also tests every registered entry.
The converse used by Markov is the cover in `Cloud`. -/
structure Tests (B : Model) (n j b : ℕ) extends Cloud B n j b where
  pass : ∀ z, z ∉ B.bad b j → ∀ a, (price a).cost z < 1

/-- Evaluate a test on the actual private translate, using
the original index of the thinned cloud. -/
theorem Tests.passes {T : Templates B} {s : ℕ → ℕ}
    (c : ∀ b, Tests B n j b) (r : (T.retain s).experiment.Outcome)
    {i q : ℕ} (h : r.ok j i q) (a : Fin n) :
    ((c (s (r.index i))).price a).cost
      ((T.retain s).pair r i, (T.retain s).action.angle r.phase +
        q • (T.retain s).action.v) < 1 :=
  (c _).pass _ (T.original r h) a

end
end SectionConjecture.LogBound.Planning

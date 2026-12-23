import SectionConjecture.LogBound.PriceRows.Tagged

/-!
# Matched row bounds across alternatives

Equations (23.1)–(23.3) and Proposition 12.1. Apply the
moment estimate on each original component before imposing
the working event.
-/

namespace SectionConjecture.LogBound.PriceRows

noncomputable section

open MeasureTheory ProbabilityTheory Filter JointPlan RowLaws
open OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts Arith VolumeComparison
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open Flags.PhaseTests

open Sampling
attribute [local instance] Model.space Model.aux Model.prob Model.markov
  JointPlan.Source.finite JointPlan.Source.inhabited Observation.space

variable {B : Model} {b h : ℕ} {w : JointPlan.Source B b h}
  {c : Channel w} {band : Scales.Band} {k u C : ℝ}

/-- A matched test, including the actual error on the whole
channel and its bounds on each individual alternative. -/
structure Priced (c : Channel w) where
  f : c.observe.X → ℝ
  q : w.I → ℝ
  bound : ∀ i, Fund (c.observe.source i) f (q i)

namespace Priced

variable (g : Priced c)

/-- Register the test at its specified threshold. Its error
already includes the threshold factor on the good set. -/
def row : Entry w :=
  RowLaws.entry c (f := g.f) (a := 1) zero_le_one fun i => ⟨g.q i, g.bound i⟩

/-- The price is the sampled value of the test itself. -/
theorem cost (z : B.Point b) : g.row.cost z = g.f (c.observe.see z) := one_mul _

/-- If the numerical estimates hold individually, one can
use the largest of the original moment bounds. This requires
no maximum of sampled errors, and no bound for the number of
alternatives. For the internal trace use the mean instead. -/
theorem rate (hq : ∀ i, ∃ x : RowCost.Input band k u, RowTests.Estimate x C c.L (g.q i)) :
    g.row.Rate band k u C := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ g.q Finset.univ_nonempty
  obtain ⟨x, hx⟩ := hq i
  exact RowLaws.uniform c zero_le_one (fun j => ⟨g.q j, g.bound j⟩) x
    (fun j => (g.bound j).raise (hi j (Finset.mem_univ _))) (by rwa [one_mul])

end Priced

end
end SectionConjecture.LogBound.PriceRows

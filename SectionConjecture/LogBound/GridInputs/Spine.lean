import SectionConjecture.LogBound.GridInputs.Assembly
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.PathRepresentatives

/-!
# A realized path through the clamped pair

[A, §G.6]. For a large stop parameter the slow nodes form a
complete metric space `𝒫`, on which the heat operation fixes the
clamped activation pair `S`. Extending `S` in both directions gives
a path, realized by kept representatives with every edge of low cost.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric SweepEstimates

private local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
private local instance : Arena.Facts := Arena.Facts.holds
private local instance : Digit := ⟨2, Nat.prime_two⟩

/-- **Large, needs further decomposition.** [A, §G.6, lines 12923–13030]:
the metric `ρ` on slow nodes and the space `𝒫` (lines 12933–12947),
Lemma G.7 (`lem:heat-paths`, lines 12956–12989), the ladder
(lines 12991–13005) and the extension by Banach's fixed point
(lines 13007–13030).

For every large stop parameter `C`, the kept nodes of the oven
`(K, C)` have the exact metric quotient `𝒫` (`Cabin.Exact`), and a
path in `𝒫` indexed by all of `ℤ`, at the clamped pair `S` in
positions 0 and 1, is realized by kept representatives with every
consecutive pair of low cost. [A] obtains paths as long as desired
in both directions. Choosing one representative at every vertex at
once is the diagonalization in the proof of Lemma G.7; openai/math
states this step as `Cabin.Spine`. -/
theorem spine : ∀ᶠ C in atTop, ∀ (Z : ThermalSequence ℕ) (a : Activation Z.B), Z.Actual a →
    a.TracedActivation Z.K CuspComparison.bound →
    (∃ R : LevelThreeModel, a.Theta Z.K R.p) →
    ∃ p : Cabin (Oven.mk Z.K C), p.Exact ∧
      ∃ (v : runway.s → p.P) (y : runway.s → Stick Z.B),
        p.Realizes Vec.gauge stride y v ∧ p.Anchored a runway v := by
  sorry

end

end SectionConjecture.LogBound.GridInputs

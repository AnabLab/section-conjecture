import SectionConjecture.LogBound.GridInputs.Assembly
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.PathRepresentatives

/-!
# Spacing along the sliced path

[A, §G.6]. The conservation law (G3) propagates the shifted defects
of the distinguished edge along the sliced path, so consecutive
vertices are at defect `T` in both directions and at squared
distance `2T²`.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric SweepEstimates

private local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
private local instance : Arena.Facts := Arena.Facts.holds
private local instance : Digit := ⟨2, Nat.prime_two⟩

/-- **Large, needs further decomposition.** [A, §G.6, lines 13041–13047],
with (G3) (`eq:G3`, line 12758), (D7) (`eq:D7`, line 8428) and the
diamond formulas of Sections D.8 (`sec:D8`, line 8408) and F.8
(`sec:F8`, line 11139).

For every large stop parameter `C`, slice kept representatives of a
path through `S` (`InSitu`) to an interior interval of width `T`,
whose slices at positions 0 and 1 are the activations. Then every
consecutive pair has `D(a,b) = D(b,a) = T` and `d(a,b)² = 2T²` in
macroscopic units. -/
theorem spacing : ∀ᶠ C in atTop, ∀ (Z : ThermalSequence ℕ) (a : Activation Z.B), Z.Actual a →
    a.TracedActivation Z.K CuspComparison.bound →
    (∃ R : LevelThreeModel, a.Theta Z.K R.p) →
    ∀ (c : Core) (x : ℤ → ComplexBandFamily Z.B c.t Unit),
      InSitu (Oven.mk Z.K C) Vec.gauge a c x →
      (x 0).obj = (a.minus c.t).obj → (x 1).obj = (a.plus c.t).obj →
      ∀ j : ℤ, (x j).obj.D (x (j + 1)).obj = algebraMap ℝ _ c.t.width ∧
        (x (j + 1)).obj.D (x j).obj = algebraMap ℝ _ c.t.width ∧
        (x j).obj.sq (x (j + 1)).obj = algebraMap ℝ _ (2 * c.t.width ^ 2) := by
  sorry

end

end SectionConjecture.LogBound.GridInputs

import SectionConjecture.LogBound.GridInputs.Assembly
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.PathRepresentatives

/-!
# Conjugation reverses the sliced path

[A, §G.6]. Conjugation reverses the sliced path about the
distinguished edge, in macroscopic order.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric SweepEstimates

private local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
private local instance : Arena.Facts := Arena.Facts.holds
private local instance : Digit := ⟨2, Nat.prime_two⟩

/-- **Large, needs further decomposition.** [A, §G.6, lines 13048–13051],
with Section G.2 (`sec:G2`, line 12266) and (G3) (`eq:G3`,
line 12758).

For every large stop parameter `C`, slice kept representatives of a
path through `S` (`InSitu`) to an interior interval, whose slices at
positions 0 and 1 are the activations. Conjugate reversal preserves
the energy, and (G3) at zero shift propagates the two order
comparisons from the distinguished edge. So conjugation maps the
vertex at `j` to the vertex at `1 - j`, in macroscopic order. -/
theorem reversal : ∀ᶠ C in atTop, ∀ (Z : ThermalSequence ℕ) (a : Activation Z.B), Z.Actual a →
    a.TracedActivation Z.K CuspComparison.bound →
    (∃ R : LevelThreeModel, a.Theta Z.K R.p) →
    ∀ (c : Core) (x : ℤ → ComplexBandFamily Z.B c.t Unit),
      InSitu (Oven.mk Z.K C) Vec.gauge a c x →
      (x 0).obj = (a.minus c.t).obj → (x 1).obj = (a.plus c.t).obj →
      ∀ j : ℤ, (x j).obj.conj = (x (1 - j)).obj := by
  sorry

end

end SectionConjecture.LogBound.GridInputs

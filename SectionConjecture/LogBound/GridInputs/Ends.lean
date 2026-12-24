import SectionConjecture.LogBound.GridInputs.Assembly
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.PathRepresentatives

/-!
# The sliced path at the distinguished edge

[A, §G.6], passing from interleaving to order equality. At the two
positions identified with the clamped activations, the interior
slices of the representatives are the activations themselves.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric SweepEstimates

private local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
private local instance : Arena.Facts := Arena.Facts.holds
private local instance : Digit := ⟨2, Nat.prime_two⟩

/-- **Large, needs further decomposition.** [A, §G.6, lines 13032–13040],
with Sections D.9 (`sec:D9`, line 8583) and F.8 (`sec:F8`,
line 11139); both entries of `S` lie in `𝒫` (lines 12945–12946).

For every large stop parameter `C`, slice kept representatives of a
path through `S` (`InSitu`) to an interior interval. Identification
in `𝒫` at positions 0 and 1 gives interleaving at every positive
shift with the two pure activations. So the slices there agree in
order with the activations for the smaller interval. -/
theorem ends : ∀ᶠ C in atTop, ∀ (Z : ThermalSequence ℕ) (a : Activation Z.B), Z.Actual a →
    a.TracedActivation Z.K CuspComparison.bound →
    (∃ R : LevelThreeModel, a.Theta Z.K R.p) →
    ∀ (c : Core) (x : ℤ → ComplexBandFamily Z.B c.t Unit),
      InSitu (Oven.mk Z.K C) Vec.gauge a c x →
      (x 0).obj = (a.minus c.t).obj ∧ (x 1).obj = (a.plus c.t).obj := by
  sorry

end

end SectionConjecture.LogBound.GridInputs

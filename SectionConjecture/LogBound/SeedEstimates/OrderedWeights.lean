import SectionConjecture.LogBound.SeedEstimates.MovingDiagram
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Comparison

/-!
# Ordered sums of the ordinary marked weights

For #2721 and #3911, before specialization and before changing the lattice.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags

variable {P : Type} {i j : FI}

/-- The ordered sum retains the two rational weight flags in their
original Betti coordinates, including at the cut before specialization. -/
theorem WeightAt.OrderedSum (A : P → PointComparison i) (B : P → PointComparison j)
    (W : ModuleFlag ℚ i) (Z : ModuleFlag ℚ j) :
    WeightAt A W → WeightAt B Z →
      WeightAt (n := FI.of (i.α ⊕ j.α)) (fun p => (A p).sum (B p)) (W.plus Z) := by
  intro hA hB p k
  rw [ModuleFlag.scale_plus]
  ext v
  rw [ModuleFlag.mem_plus, hA p k, hB p k]
  exact mem_sumSub.symm

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

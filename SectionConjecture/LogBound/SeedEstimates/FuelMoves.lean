import SectionConjecture.LogBound.SeedEstimates.NodeVertices
import SectionConjecture.LogBound.SeedEstimates.PlanFuels

/-!
# The hot turn at the fuel node

Trmark 188–211. The system used by the plan and the tensor at the
home of the ordered sections share a single vertex. The index of this
vertex comes from its subplan. The index on the tower comes from the
input at the code. Keep both indices until identifying the subplan.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period Motion
open scoped LaurentSeries

variable {H : Hall} {R : Type} [CommRing R] [Tangent.Current]
    {φ : EmbeddingReturn H → R →+* ℂ} {i : FI} {U : EmbeddingReturn H → PointComparison i}
    {F : ∀ (L : Type) [Field L], (R →+* L) → ModuleFlag L⸨X⸩ i}

/-- The index of the horizontal copy at this occurrence is precisely
the input index of the ordered tower, even if the same input occurs twice. -/
theorem Plan.fuel_index (p : Plan φ i U F) (c : p.tree.Code) :
    p.nodeIx (p.fuelNode c) = (p.tree.input c).2.n :=
  congrArg (fun t => t.n) (p.nodeSub_fuelNode c)

/-- The integral system at this node reads the original turn zero,
in exactly the basis used for the input of the ordered tower. -/
theorem Plan.fuel_moves (p : Plan φ i U F) (inputs : ∀ s ∈ p.inputs, OnDesk s.shot 1)
    (c : p.tree.Code) (q : EmbeddingReturn H) :
    HEq (q.move (p.nodeVertex inputs (p.fuelNode c)).system)
      (((p.tree.input c).2.shot q).move 0) := by
  refine (heq_of_eq ((p.nodeVertex inputs (p.fuelNode c)).moves q)).trans ?_
  rw [p.nodeSub_fuelNode]
  apply heq_of_eq
  simp [Plan.basis, Motion.frame, Motion.read]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

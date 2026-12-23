import SectionConjecture.LogBound.Pivot.Display
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ColumnCosts

/-!
# Cost of moving leaf ports at the finite place

Lemma 22.2 (`lem:pivot`). Valued probes require only locality.
The operator is the same sum of disjoint transfers as at infinity.
The number of leaves, fixed before taking the limit, controls
the cost of that sum.
-/

open Matrix

namespace SectionConjecture.LogBound.Pivot

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel.Pairing Filter

variable [HasFullValueGroup]

namespace Slots

variable {M N P : PortLayout} {J : Type} [Fintype J]
  (F : Slots M N J) (G : Slots M P J)

/-- Cost per direction depends only on the radii and leaf count.
No dimension of the original register appears. -/
theorem transfer_costₚ [Nonempty J] {t : ℝ} (ht : 0 < t) :
    ValuedColumnCost t N P (F.transfer G) ((2 * max N.rad P.rad + t) * bits J) := by
  have one (j : J) : ValuedColumnCost t N M (F.read j) 0 :=
    ValuedColumnCost.probe t (F.loc j)
  have two (j : J) : ValuedColumnCost t P M (G.read j) 0 :=
    ValuedColumnCost.probe t (G.loc j)
  have each (j : J) : ValuedColumnCost t N P ((G.read j)ᵀ * F.read j) 0 := by
    simpa using (two j).transpose.mul (one j)
  simpa only [transfer, zero_add] using ValuedColumnCost.sum ht each

end Slots

end
end SectionConjecture.LogBound.Pivot

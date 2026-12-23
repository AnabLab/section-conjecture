import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.Selection
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.FieldConstruction

/-!
# One receiving valuation for both directions

Section 23.8 and Lemma 22.2 (`lem:pivot`). Use the
generic phase data of [S] also for the embedding of the local
field at p into the full value group model.
-/

namespace SectionConjecture.LogBound.Reverse

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison.PriceSelection PadicSchanuel.LocalWeights
variable (p : ℕ) [Fact p.Prime]

/-- The countable family of slots and the local price use the
same valuation. The choice precedes all finite programs. -/
structure Place (p : ℕ) [Fact p.Prime] where
  [valuation : HasFullValueGroup]
  phases : Fountain p

/-- Choose a common valuation and the entire list of phases at p. -/
theorem available : Nonempty (Place p) := by
  let _ : SamplingBound := SamplingBound.of_prerequisites
  let _ : Wellspring := Wellspring.of_prerequisites
  obtain ⟨v, ⟨g⟩⟩ := wellspring p
  exact ⟨@Place.mk p _ v g⟩

variable {p}

/-- The embedding used in a program is the one used in the
finite-place average. -/
def Place.localPrice (c : Place p) :
    @LocalPriceExtension p _ c.valuation.toUltrametricAbsoluteValue :=
  let _ := c.valuation
  c.phases.deluge.lift

end
end SectionConjecture.LogBound.Reverse

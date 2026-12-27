import SectionConjecture.LogBound.TraceRows.Slots

/-!
# The prescribed perturbation slots in the ordinary angles

Lemma 22.4, trmean 316–323. Only the angles in the given embedding
move under the inner integral. The private angles stay in the outer law.
-/

namespace SectionConjecture.LogBound.TraceRows.Slots

noncomputable section

open RowLaws
open scoped Classical

variable {v : Parameters} {g : ℕ} (e : Fin g ↪ Fin v.ordinary)

/-- Keep the given order of the perturbation coordinates, numbering the
remaining ordinary slots by their finite complement. -/
def ofEmbedding : Slots v g where
  rest := Fintype.card ((Set.range e)ᶜ : Set (Fin v.ordinary))
  order := (Equiv.sumComm ..).trans
    ((Equiv.sumCongr (Equiv.ofInjective e e.injective)
      (Fintype.equivFin ((Set.range e)ᶜ : Set (Fin v.ordinary))).symm).trans (Equiv.Set.sumCompl (Set.range e)))

theorem ofEmbedding_order (j : Fin g) :
    (ofEmbedding e).order (.inr j) = e j := rfl

/-- Reassembly in the actual designated slots. -/
theorem ofEmbedding_slot
    (z : UnitAddTorus (Fin (ofEmbedding e).rest) × UnitAddTorus (Fin g)) (j : Fin g) :
    (ofEmbedding e).insert z (e j) = z.2 j :=
  (ofEmbedding e).slot z j

end
end SectionConjecture.LogBound.TraceRows.Slots

import SectionConjecture.LogBound.OperandSheets.Banks

/-!
# Install the actual pair at the registered row count

Proof-PrescribedRows §§3–4. Only the equality of the row counts
needs transport. Keep the gate block itself unchanged so its rows,
slots and scores still compute at the original addresses.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandSheets

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open scoped Classical

open PriceRows MarkedCatalogue CostedLists SignedSamples

variable {D : Design} {h o : ℕ}

namespace Banks.Fits
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable {k M : ℝ} {b j : ℕ} {E : Envelope} {hk : 2 ≤ k}
  {A : Banks D h o} (a : A.Fits hk b j M E)
  {d₀ d : ℕ} {Y : Type} (T : ProgramTerms d₀ d Y)
  (ν : Request d₀ d) (y : Y) (t : LogBound.Test)
  (he : T.pair b j ν y t =
    ⟨D.α, D.pair.term (signal k j) false, D.pair.term (signal k j) true⟩)

/-- Price by the term count of the very entry being issued. -/
def issue (a : A.Fits hk b j M E)
    (he : T.pair b j ν y t =
      ⟨D.α, D.pair.term (signal k j) false, D.pair.term (signal k j) true⟩) :
    GateBlock.AtPrice hk b j h o M E (T.rows b j ν y t) where
  block := (a.price false).block
  size := (a.price false).size
  exact i := ((a.price false).exact i).trans
    (D.pair.program T b j ν y t (units hk b j).R_pos false he).2

theorem issue_rows (i : Fin h) :
    (a.issue T ν y t he).block.rows i = ((A.row i).sheet (signal k j) false).data := rfl

theorem issue_internal (i : Fin h) :
    (a.internal.issue T ν y t he).block.rows i =
      ((A.row i).internal.sheet (signal k j) false).data := rfl

end Banks.Fits

end
end SectionConjecture.LogBound.OperandSheets

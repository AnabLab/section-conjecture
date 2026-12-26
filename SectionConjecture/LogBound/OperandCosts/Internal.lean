import SectionConjecture.LogBound.OperandSheets.Orders

/-!
# Internal H at ordinary prices

Proof-PrescribedRows §§4, 6–8. Remove the two last gates on the
same bank and account for the remaining motions separately.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandCosts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open scoped Classical

open PriceRows MarkedCatalogue CostedLists SignedSamples
open OperandSheets

variable {D : Design} {h o : ℕ} {k M : ℝ} {b j : ℕ} {E : Envelope} {hk : 2 ≤ k}
  {A : Banks D h o}
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

/-- The internal comparison may use ordinary depths and a budget
for the moving leaves alone. The phase, slots and root orders are
inherited from the lead block. -/
structure Inside (A : Banks D h o) where
  S : A.L → ℝ
  s : GrowthBudget A.K A.e

namespace Inside

variable (I : Inside A)

/-- The bank before the terminal actions, at the internal prices. -/
def banks : Banks D h o := { A.internal with S := I.S, s := I.s }

/-- Only the pit, depth and motion bounds must be checked again. -/
structure Paid (hk : 2 ≤ k) (b j : ℕ) (E : Envelope) : Prop where
  depth : ∀ l, 0 < I.S l
  pit : tick b * (5 * I.s.pit I.S) ≤ signal k j * E.F
  motion : ∀ i l, I.s.Carries ((A.row i).placement.motion l)

variable {I}

theorem Paid.fits (p : I.Paid hk b j E) (a : A.Fits hk b j M E) :
    I.banks.Fits hk b j M E where
  pos := a.pos
  depth := p.depth
  pit := p.pit
  letters := a.letters
  margin := a.margin
  heat := a.heat
  size := a.size
  paid i := (A.row i).paid_internal I.s (p.motion i)

end Inside

/-- The marked banks do not depend on the score margin. -/
theorem enlarge (a : A.Fits hk b j M E) {M' : ℝ} (hle : D.pair.scoreBound + M' ≤ E.F) :
    A.Fits hk b j M' E :=
  { a with margin := hle }

variable {d₀ d : ℕ} {Y : Type} (T : Instructions d₀ d Y)
    (ν : Request d₀ d) (y : Y) (t : LogBound.Test)
    {A : Banks (T.design b j ν y t) h o} (a : A.Fits hk b j M E)
    {I : Inside A} (p : I.Paid hk b j E)
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

/-- Changing the internal costs keeps the entire unstruck sheet.
The comparison of all the fields at a strike is therefore still
`Banks.Fits.registered_internal`. -/
theorem internal_row (i : Fin h) :
    ((p.fits a).registered T ν y t).block.rows i =
      (a.internal.registered T ν y t).block.rows i := rfl

end
end SectionConjecture.LogBound.OperandCosts

import SectionConjecture.LogBound.PriceChange.FixedPrice
import SectionConjecture.LogBound.PriceChange.ArithmeticWindow
import SectionConjecture.LogBound.PriceBounds.WindowCalendar

/-!
# Read the original H pages against the issued menu bound

Trchoice 371–425, trcal 194–258. Use the two reserved recipes at the
same entry. This comparison only needs the recorded invoice and the
bound chosen with the menu, so it precedes the measured trial.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open Filter OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation
open Circuit CAT Window VolumeComparison HodgeBounds HodgeBounds.DiagramBounds
open HodgeBounds.FourierGates Seating Arena SeedCompilation Transport
open Construction BoundaryCosts Schanuel.ThermalPrice PriceBounds
open LeafPlacement LeafTemplates PriceRows OperandLetters OperandSheets CostedLists
open scoped Classical Alphabet

namespace SeedEstimates.Budget

variable [Digit] [OriginalSpaceLaws] {B : Type} [Fintype B] {ι : B → Type}
    [∀ z, Finite (ι z)] {N : ℕ} {T J A ε : ℝ} (v : Budget ι N T J A ε)

/-- Read a prepared page at the cap of its own reserved recipe.
The plan and sample can be chosen after the cap. -/
theorem crew_of_bill {k : ℝ} {R : B → ℕ → Type} {p : Plan R N}
    {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y] {m : SampleProduct ι R Y}
    (ready : Ready k m p) (η : ℝ) (n : ℕ)
    (hc : Capacity (counter k (melodies k η) n) n)
    {D : ℕ} {r : Recipe} {cost : ℝ}
    (same : v.invoice.recipe = r) (fee : v.invoice.budget ≤ cost)
    (bound : cost + HodgeBounds.DiagramBounds.size r.pile ≤ (D : ℝ)) :
    let d := v.invoice.order k m p
    Crew VolumeComparison.tick atTop k (signal k n) D
      ((counter k (melodies k η) n).table (Y × d.W) d.pile) := by
  obtain ⟨hr, hw⟩ := v.issued.sign _ _ _ ready
  rw [← same, ← hr] at bound
  refine ((hc.page _ hw).prod (crew_modes _ hc.mode (v.invoice.order k m p).pile)).mono ?_
  rw [mul_one]
  exact (add_le_add_left fee _).trans bound

end SeedEstimates.Budget
end
end SectionConjecture.LogBound

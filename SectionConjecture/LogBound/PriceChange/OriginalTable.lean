import SectionConjecture.LogBound.PriceChange.IssueRow

/-!
# The full coordinate comparisons used by the hot opening

The ledger only fixes the seed tower and the depth. Record the comparisons
on the same table point that gives the columns of the moving row.
-/
set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open HodgeState Matrix RootedSweep PriceChange
open Wire.Letters
open scoped Grid Alphabet

variable {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    {B : Type} [Fintype B] {ι : B → Type} [∀ b, Finite (ι b)]
    {k J α : ℝ} {v : Moving ι k J α} {Y : Type} [Fintype Y]

variable {frames : ∀ s, SeedFrames (hall s)} {levels : Sd → ℕ}
    {row : Σ p : HRead v, p.moving.Chart Y}

/-- Original coordinates at every occupied bin, before reduction to
the precision of the bin. At issue use `BeltSource.table_of_word_full`
and `IssuedBins.register` with that same family of points. -/
def HRead.Registered.Original (r : HRead.Registered frames levels row) : Prop :=
  let _ := r.decEq
  let _ := r.fintype
  ∀ b g h,
    let t := (r.table.point b g h).table
    (∀ x, HEq (t.base x) x) ∧ (∀ x, HEq (t.line x) x) ∧
    (∀ x, HEq (t.read x) x) ∧ (∀ a, HEq (t.deck.symm a) a)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
end

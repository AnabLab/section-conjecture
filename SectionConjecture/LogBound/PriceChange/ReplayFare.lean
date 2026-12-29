import SectionConjecture.LogBound.PriceChange.TerminalPieces
import SectionConjecture.LogBound.PriceChange.ScheduledFare
import SectionConjecture.LogBound.PriceChange.ResetLast

/-!
# Pay the issued terminal at the original H ordinal

Trchoice 34–107 and trcal 194–258. The first entry of the stored
list is the ramp. Its tail contains exactly the pure coordinate
steps. Repeating a mark in a window and applying its designated
permutation do not increase the terminal price.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.PriceChange.TerminalBudget.Schedule

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds PriceBounds ScalarSteps
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance

attribute [local instance] Run.fin Run.dec

variable {J K X : Type} [Field K] [NumberField K] {e : J → ℕ+}
    {ramp regular : GrowthBudget K e} {extra : ℕ}

variable [Fintype X] [DecidableEq X] {k : ℝ} {L : ℕ}
    (orders : SharedOrders k L) (r i : ℕ)

local notation "width₀" => Calendar.width orders r i

variable [Fintype J]

/-- The whole terminal is paid on precisely the same mode register. -/
theorem fromPieces_carries_fare (u : Fin (extra + 1) → Piece K e (Fin width₀ × X))
    (paid : ∀ j, (u j).cost.Carries (u j).unit)
    (charge : (fromPieces orders r i u).cost ≤ sharedFare extra ramp regular) :
    (sharedFare extra ramp regular).Carries (fromPieces orders r i u).unit :=
  (fromPieces_paid orders r i u paid).up charge

end SectionConjecture.LogBound.PriceChange.TerminalBudget.Schedule

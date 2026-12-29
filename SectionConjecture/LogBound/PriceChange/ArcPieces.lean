import SectionConjecture.LogBound.PriceChange.ReplayFare

/-!
# Terminal pieces in the original arc order

Trchoice 407–421 and trcal 194–258. Charge the list of pieces before
any archimedean reading. Each subsequent reading uses the pieces
indexed by the original mark, independently of its repeated window.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds PriceBounds ScalarSteps
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance FullRows

attribute [local instance] Run.fin Run.dec

variable {J K X : Type} [Fintype J] [Field K] [NumberField K] {e : J → ℕ+}
    [Fintype X] [DecidableEq X] {k : ℝ} {L : ℕ}
    (orders : SharedOrders k L) (r i extra : ℕ)

local notation "D" => Calendar.width orders r i

/-- The raw terminal matrix of the ramp and of each pure step. -/
abbrev ArcMatrices (X : Type) := Fin (extra + 1) → Matrix (Fin D × X) (Fin D × X) ℂ

/-- One issued list of pieces. The predicate on the port and raw steps
specifies which readings are used at this ordinal. -/
structure ArcPieces (ramp regular : GrowthBudget K e)
    (used : Port J K .arch → ArcMatrices orders r i extra X → Prop) where
  w : Fin (extra + 1) → Piece K e (Fin D × X)
  paid : ∀ a, (w a).cost.Carries (w a).unit
  charge : (Schedule.fromPieces orders r i w).cost ≤ sharedFare extra ramp regular
  read : ∀ p raw, used p raw → ∀ a, (w a).Reads p (raw a)

namespace ArcPieces

variable {orders r i extra} {ramp regular : GrowthBudget K e}
    {used : Port J K .arch → ArcMatrices orders r i extra X → Prop}
    (w : ArcPieces orders r i extra ramp regular used)

/-- Stored terminal action, in the same coordinates as the price. -/
def unit : Air J K (issuedModes orders r extra i × X) :=
  (Schedule.fromPieces orders r i w.w).unit

/-- The lead terminal invoice pays the entire list, including an empty pure part. -/
theorem carries : (sharedFare extra ramp regular).Carries w.unit :=
  Schedule.fromPieces_carries_fare orders r i w.w w.paid w.charge

variable {A B : Type} {usedAt : B → Port J K .arch → ArcMatrices orders r i extra X → Prop}
    (list : ∀ b, ArcPieces orders r i extra ramp regular (usedAt b))

/-- Read the terminal array of the receipt at the ordinal selected by
the original order, preserving the actual action on the issued register. -/
theorem at_mark (order : A ≃ B) {mode : Reg ℕ}
    (units : A → Air J K (mode i × X))
    (same : ∀ a, HEq (units a) (list (order a)).unit)
    (a : A) (p : Port J K .arch) (raw : ArcMatrices orders r i extra X) (h : usedAt (order a) p raw) :
    HEq (units a) (Schedule.fromPieces orders r i (list (order a)).w).unit ∧
    ∀ j, ((list (order a)).w j).Reads p (raw j) :=
  ⟨same a, (list (order a)).read p raw h⟩

end ArcPieces
end
end SectionConjecture.LogBound.PriceChange.TerminalBudget

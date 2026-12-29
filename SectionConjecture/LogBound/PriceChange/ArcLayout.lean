import SectionConjecture.LogBound.PriceChange.ArcPieces

/-!
# The terminal actions on the paid layout

The replica determines the mode register. The invoice records the
number of pure steps by cardinality. Match both with the same fixed
schedule before choosing a port, retaining the equality used by
`ArcPieces.at_mark` at every original ordinal.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget.ArcPieces

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds PriceBounds ScalarSteps
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance FullRows

attribute [local instance] Run.fin Run.dec

variable {J K X B : Type} [Fintype J] [Field K] [NumberField K] {e : J → ℕ+}
    [Fintype X] [DecidableEq X] {k : ℝ} {L : ℕ}
    {orders : SharedOrders k L} {r i extra : ℕ} {ramp regular : GrowthBudget K e}
    {usedAt : B → Port J K .arch → ArcMatrices orders r i extra X → Prop}

/-- Supply the terminal units and their prices for a replay. The port
test for each unit remains the one on the corresponding schedule. -/
theorem on_layout (pieces : ∀ b, ArcPieces orders r i extra ramp regular (usedAt b))
    {mode : Reg ℕ} (layout : mode = issuedModes orders r extra)
    {n : ℕ} (count : n = extra) :
    ∃ units : B → Air J K (mode i × X),
      (∀ b, (ramp.merge (regular.dilate n)).Carries (units b)) ∧
      ∀ b, HEq (units b) (pieces b).unit := by
  subst mode
  subst n
  exact ⟨fun b => (pieces b).unit, fun b => (pieces b).carries, fun _ => HEq.rfl⟩

end
end SectionConjecture.LogBound.PriceChange.TerminalBudget.ArcPieces

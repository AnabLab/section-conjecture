import SectionConjecture.LogBound.OperandCosts.Charges
import SectionConjecture.LogBound.PriceChange.ScheduledFare

/-!
# The four charges of a bank priced from two families and a shared fare

Trchoice 6–9, 34–107 and 165–206, addendum Proposition 44. When the budget of a bank is the
common price of a moving and a scalar family with a shared terminal fare, its four charges
are the supremum of the moving family (point), the supremum of the scalar family (seed),
the full ramp (motion) and the dilated regular fare (Taylor). The ordinary test then follows
from the four offset bounds and the four slope payments on each axis.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.OperandCosts

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open PriceRows MarkedCatalogue CostedLists SignedSamples Scales PriceBounds
open OperandSheets PriceChange PriceChange.TerminalBudget

attribute [local instance] Banks.finite Banks.field Banks.number

variable {D : Design} {h o m : ℕ} {k : ℝ} {b j : ℕ} {A : Banks D h o} {F H s g C₁ C₂ : ℝ}
    {c : Cutoffs k (Flags.Amplitude.dyadic m) b j}
    {I : Type} [Fintype I] (u v : I → GrowthBudget A.K A.e) (extra : ℕ)
    (ramp regular : GrowthBudget A.K A.e)

/-- The four charges of a bank whose budget is the common price with a shared fare. -/
def Charges.ofPrice (hs : A.s = GroupBudget.price u v (sharedFare extra ramp regular))
    (count : (Fintype.card A.L : ℝ) ≤ F)
    (first : (Finset.univ.sup u).offset ≤ C₁) (second : (Finset.univ.sup v).offset ≤ C₂)
    (moving : ramp.offset ≤ g * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving)))
    (scalar : (regular.dilate extra).offset ≤ g * ((1 + 2 ^ c.taylor) * k)) :
    Charges A F H g C₁ C₂ c where
  point := Finset.univ.sup u
  seed := Finset.univ.sup v
  motion := ramp
  taylor := regular.dilate extra
  count := count
  budget := hs
  first := first
  second := second
  moving := moving
  scalar := scalar

/-- **The ordinary test for a bank priced from two families and a shared fare**, from the
four offset bounds and the four slope payments at the common height on every axis. -/
theorem common_of_price (hk : 2 ≤ k) (hg : 0 < g) (hH : 0 < H)
    (hs : A.s = GroupBudget.price u v (sharedFare extra ramp regular))
    (count : (Fintype.card A.L : ℝ) ≤ F)
    (first : (Finset.univ.sup u).offset ≤ C₁) (second : (Finset.univ.sup v).offset ≤ C₂)
    (moving : ramp.offset ≤ g * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving)))
    (scalar : (regular.dilate extra).offset ≤ g * ((1 + 2 ^ c.taylor) * k))
    (pays : ∀ l : A.L,
      AxisCharge g H (k ^ s) ((Finset.univ.sup u).slope l) (A.S l) ∧
      AxisCharge g H (k ^ s) ((Finset.univ.sup v).slope l) (A.S l) ∧
      AxisCharge g H (k ^ s) (ramp.slope l) (A.S l) ∧
      AxisCharge g H (k ^ s) ((regular.dilate extra).slope l) (A.S l)) :
    Common A F H s g C₁ C₂ c :=
  (Charges.ofPrice u v extra ramp regular hs count first second moving scalar).common hk hg hH
    pays

end SectionConjecture.LogBound.OperandCosts
end

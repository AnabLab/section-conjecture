import SectionConjecture.LogBound.OperandCosts.TerminalSlopes

/-!
# Moving the fixed price to the seed allowance

Trchoice 65–107 and Addendum Proposition 44. Splitting a terminal budget into its
fixed and moving costs leaves the total budget unchanged. One can thus use the
original gates and poles when constructing the bank.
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
open Scales PriceBounds

attribute [local instance] Banks.finite Banks.field Banks.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {D : Design} {h o m : ℕ} {k : ℝ} {b j : ℕ}
    {A : Banks D h o} {B : Band} {a s g H C₁ C₂ : ℝ}
    {c : Cutoffs k (Flags.Amplitude.dyadic m) b j}

variable {F X Y S v : ℝ}

namespace Charges

variable (point seed ramp fixed moving taylor : GrowthBudget A.K A.e)
    {C₀ : ℝ} (count : (Fintype.card A.L : ℝ) ≤ F)
    (budget : A.s = point.merge (seed.merge (ramp.merge taylor)))
    (split : ramp = fixed.merge moving)
    (hp : point.offset ≤ C₁) (hs : seed.offset ≤ C₂) (hf : fixed.offset ≤ C₀)
    (hm : moving.offset ≤ g * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving)))
    (ht : taylor.offset ≤ g * ((1 + 2 ^ c.taylor) * k))

/-- Charge the fixed part of the terminal offset to the second constant. -/
def of_split : Charges A F H g C₁ (C₂ + C₀) c where
  point := point
  seed := seed.merge fixed
  motion := moving
  taylor := taylor
  count := count
  budget := by
    rw [budget, split]
    simp only [GrowthBudget.merge_assoc]
  first := hp
  second := by rw [offset_merge]; exact add_le_add hs hf
  moving := hm
  scalar := ht

/-- The four original slope estimates still suffice. The fixed budget has no
slope, and the moving part uses exactly the original ramp slopes. -/
theorem pays_of_split (hfixed : fixed.h = 0) (hmoving : moving.h = ramp.h) (l : A.L)
    (p : AxisCharge g X Y (point.slope l) (A.S l))
    (s : AxisCharge g X Y (seed.slope l) (A.S l))
    (r : AxisCharge g X Y (ramp.slope l) (A.S l))
    (t : AxisCharge g X Y (taylor.slope l) (A.S l)) :
    (of_split point seed ramp fixed moving taylor count budget split hp hs hf hm ht).Pays
      l X Y := by
  refine ⟨p, s.of_le ?_, r.of_le ?_, t⟩
  · have hz : fixed.slope l = 0 := by simp [GrowthBudget.slope, hfixed]
    exact (slope_merge_le seed fixed l).trans_eq (by rw [hz, add_zero])
  · change moving.slope l ≤ ramp.slope l
    simp only [GrowthBudget.slope, hmoving, le_refl]

end Charges

end
end SectionConjecture.LogBound.OperandCosts

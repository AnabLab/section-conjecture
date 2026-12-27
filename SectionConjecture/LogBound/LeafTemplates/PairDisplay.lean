import SectionConjecture.LogBound.LeafTemplates.Board

/-!
# The templates of a moving and scalar leaf pair

Trwindow 209–221 and trmean 53–58. The two preparations use their
own lists of gates and modes. Each pair of slots has the ordered
concatenation of the two lists of widths on the common thermal scale.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafTemplates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation
open HodgeBounds RecoveryOrders LeafPlacement
open scoped Alphabet

variable {m m' : Menu}

/-- The combined list is nonnegative before any choice of pages or gates. -/
theorem pair_nonneg {k : ℝ} (hk : 0 ≤ k) (i : Slot (layout m)) (j : Slot (layout m')) :
    ∀ u ∈ sites k m i ++ sites k m' j, 0 ≤ u :=
  widths_nonneg hk (.tensor (entry m i) (entry m' j))

variable [OperatorBounds] [Digit] {P Q : SeedTable}
    {X Y : Type} [PeriodBounds.Alphabet X] [PeriodBounds.Alphabet Y]

/-- Keep the prefix property so that other inputs may still be appended
on the right before collecting the unused coordinates. -/
theorem slot_prefixes {ι : Type} (K : ArithmeticPlans ι) (C : PriceSystem ι)
    (hw : ∀ Z : Type, ∀ [PeriodBounds.Alphabet Z], ((K.row Z).safe C.mood).Warm)
    {q : Pile} (a : SeedTree P X q) (h : a.menu = m) (i : Slot (layout m)) :
    Prefixes (before K C (atSlot a (same a h) i)) (sites K.k m i) := by
  have ha := seed K C hw (atSlot a (same a h) i)
  rw [form a h i] at ha
  exact ha

variable [Stabilize.{1,1}] {A : Arena} {G : Glow A} {F : ThermalInput}
    {S : Mask (Safe F.C.mood)} (r s : RecoveryOrders G F S)
    (d : SeedPreparation P X) (e : SeedPreparation Q Y)

/-- One digit chart for a product of two actual inputs at the same cast.
The two menu witnesses and their slot indices are independent. -/
theorem pair_display (n : ℕ) (h : d.meal.menu = m) (h' : e.meal.menu = m')
    (i : Slot (layout m)) (j : Slot (layout m')) :
    Displays (before (r.K n) F.C (atSlot d.meal (same d.meal h) i) ⊠
      before (s.K n) F.C (atSlot e.meal (same e.meal h') j))
      (sites F.k m i ++ sites F.k m' j) := by
  have hw (Z : Type) [PeriodBounds.Alphabet Z] : (F.page n Z).Warm := F.warm_page n Z
  exact ((slot_prefixes (r.K n) F.C hw d.meal h i).prod
    (slot_prefixes (s.K n) F.C hw e.meal h' j)).finish

end
end SectionConjecture.LogBound.LeafTemplates

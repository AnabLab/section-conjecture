import SectionConjecture.LogBound.PriceChange.UniformInputs
import SectionConjecture.LogBound.PriceChange.UniformExpression

/-!
# Arithmetic layouts for a pair of menus

Trmean 53–88. Starting from two seed trees and a reference expression,
choose all coordinates before any specialization to a price system.
The chosen reference remains exact on the prescribed leaf.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit FlagTests HodgeBounds
open LeafTemplates LeafPlacement LeafLinks
open scoped Alphabet

variable [OperatorBounds] {ι I R : Type}

/-- Data to be retained from the original arithmetic choice. -/
structure DigitLayout (X M Y : Reg ι) (v : I → List ℝ) (r : R → List ℝ) where
  y : R → UniformPoint (X.prod Y)
  digits : ∀ l : I ⊕ R, FixedDigits (X.prod (M.prod Y)) (Sum.elim v r l).length

namespace DigitLayout

variable {X M Y : Reg ι} {v : I → List ℝ} {r : R → List ℝ}

/-- The identities hold simultaneously, including for unused leaves. -/
def Represents (a : DigitLayout X M Y v r) (x : I → UniformPoint (X.prod Y))
    (pick : R) (ref : UniformPoint (X.prod Y)) : Prop :=
  a.y pick = ref ∧
  ∀ C : PriceSystem ι, FlagTemplateLaws C → ∀ l,
    (a.digits l).point C (Sum.elim v r l).get =
      UniformPoint.insert M (Sum.elim x a.y l) C

theorem exists_of_display (M : Reg ι) (x : I → UniformPoint (X.prod Y))
    (hx : ∀ i, UniformDisplay (x i) (v i)) (pick : R) {ref : UniformPoint (X.prod Y)}
    (href : UniformDisplay ref (r pick)) (hr : ∀ i, ∀ w ∈ r i, 0 ≤ w) :
    ∃ a : DigitLayout X M Y v r, a.Represents x pick ref := by
  obtain ⟨y, he, hy⟩ := UniformDisplay.fill r pick href hr
  obtain ⟨d, hd⟩ := uniform_inputs M x y hx hy
  exact ⟨⟨y, d⟩, he, hd⟩

end DigitLayout

variable [Digit] {P Q : SeedTable} {X Y : Type} [PeriodBounds.Alphabet X]
    [PeriodBounds.Alphabet Y] {q q' : Pile} {m m' : Menu}
    (K L : ArithmeticPlans ι) (a : SeedTree P X q) (b : SeedTree Q Y q')
    (h : a.menu = m) (h' : b.menu = m')

/-- The pair of actual inputs before either gate acts. -/
def menuPair (i : Slot (layout m) × Slot (layout m')) :
    UniformPoint ((K.table X q).prod (L.table Y q')) :=
  fun C => before K C (atSlot a (same a h) i.1) ⊠ before L C (atSlot b (same b h') i.2)

/-- Choose the arithmetic layout on the transport register. In
particular the scale, menus and reference widths fix the labels
of every digit on both operands. -/
theorem menu_layout {k t : ℝ} (hk : K.k = k) (hl : L.k = k)
    (M : Reg ι) {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (pick : R) {ref : UniformPoint ((K.table X q).prod (L.table Y q'))}
    (href : UniformDisplay ref (r pick)) :
    ∃ z : DigitLayout (K.table X q) M (L.table Y q') (pairSites k m m') r,
      z.Represents (menuPair K L a b h h') pick ref := by
  refine DigitLayout.exists_of_display M _ ?_ pick href ?_
  · intro i
    have hi := uniform_pair_display K L a b h h' i.1 i.2
    rw [hk, hl] at hi
    exact hi
  · intro i w hw
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hw
    exact (fit.2 (.inr i) j).1

end
end SectionConjecture.LogBound.PriceChange

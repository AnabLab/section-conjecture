import SectionConjecture.LogBound.PriceChange.FixedDigits
import SectionConjecture.LogBound.PriceChange.Interpose
import SectionConjecture.LogBound.PriceChange.UniformFill

/-!
# The arithmetic input family for a paired marking

Trmean 53–88, trcal 449–478. The same digits work for every price
system. Include the empty scalar modes and fill unused references
before evaluating at any price.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit FlagTests
open LeafTemplates LeafLinks UniformPoint

variable [OperatorBounds] {ι : Type} {X Y : Reg ι} {u : List ℝ}

/-- Keep the permutation common to every realization. -/
theorem UniformDisplay.fixed {x : UniformPoint X} (h : UniformDisplay x u) :
    ∃ d : FixedDigits X u.length, ∀ C : PriceSystem ι, FlagTemplateLaws C →
      d.point C u.get = x C := by
  obtain ⟨D, B, π, eq⟩ := h
  exact ⟨⟨D, B, π⟩, eq⟩

theorem UniformDisplay.atPrice {x : UniformPoint X} (h : UniformDisplay x u)
    {C : PriceSystem ι} (L : FlagTemplateLaws C) (hx : (X.safe C.mood).Warm) :
    Displays (x C) u := by
  obtain ⟨d, hd⟩ := h.fixed
  rw [← hd C L]
  exact d.displays C hx

/-- Insert the transport register at the origin, keeping all widths. -/
def UniformPoint.insert (M : Reg ι) (x : UniformPoint (X.prod Y)) :
    UniformPoint (X.prod (M.prod Y)) :=
  fun C => interposeHall (X := X.safe C.mood) (Y := Y.safe C.mood) (M.safe C.mood) (x C)

open AdmissibleGate.PermTrace in
theorem UniformDisplay.insert {x : UniformPoint (X.prod Y)} (h : UniformDisplay x u)
    (M : Reg ι) : UniformDisplay (UniformPoint.insert M x) u := by
  refine (h.extra M).move ?_
  refine ⟨fun i => (Equiv.prodAssoc (X i) (Y i) (M i)).trans
    ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)), fun C _ => ?_⟩
  simp only [UniformPoint.insert, interposeHall, perm_idG, perm_assocG, perm_swapG,
    perm_par, perm_seq]

variable {I R : Type} {v : I → List ℝ} {r : R → List ℝ}

/-- Select all arithmetic permutations from the two input families.
Only their point equations involve a price system. -/
theorem uniform_inputs (M : Reg ι) (x : I → UniformPoint (X.prod Y))
    (y : R → UniformPoint (X.prod Y)) (hx : ∀ i, UniformDisplay (x i) (v i))
    (hy : ∀ i, UniformDisplay (y i) (r i)) :
    ∃ d : ∀ l : I ⊕ R, FixedDigits (X.prod (M.prod Y)) (Sum.elim v r l).length,
      ∀ C : PriceSystem ι, FlagTemplateLaws C → ∀ l,
        (d l).point C (Sum.elim v r l).get =
          UniformPoint.insert M (Sum.elim x y l) C := by
  have hd (l) : UniformDisplay (Sum.elim x y l) (Sum.elim v r l) := by
    cases l with
    | inl i => exact hx i
    | inr i => exact hy i
  choose d he using fun l => ((hd l).insert M).fixed
  exact ⟨d, fun C h l => he l C h⟩

end
end SectionConjecture.LogBound.PriceChange

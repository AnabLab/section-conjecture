import SectionConjecture.LogBound.OperandSheets.PreparedWindow

/-!
# Reading the prepared gate with letterwise prices

Trmean 190–250. The moving and seed estimates apply to one letter at a
time. The window already pays for the stored motion of each letter. Use
that budget after checking descent, without a supremum over addresses.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandSheets.Window

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open scoped Classical

variable {L K : Type} [Fintype L] [Field K] [NumberField K] {D : Design}
  {js jc : L} {n d : ℕ} [NeZero n] [NeZero d] {ι : K →+* qbar} {ζ : K}
  {h : IsPrimitiveRoot ζ d} {e : L → ℕ+} {s : GrowthBudget K e}
  {X : Type} [Fintype X] {B : Scored.Bank X} (W : Window D B L K)

/-- The original point at every prepared address, in either order.
Only the two unprepared factors have to be stored individually. -/
theorem upU_sheet_point (paid : W.Paid s) (leaf : D.I → PointLeaf n d L B.Leg)
    (hm : ∀ i, W.placement.motion i = (leaf i).point js jc n d ι h)
    (hmv : ∀ i, ∃ t : GrowthBudget K (e ∘ (leaf i).ψM), Stored ι t (leaf i).gM)
    (hseed : ∀ i, ∃ t : GrowthBudget K (e ∘ (leaf i).ψS), Stored ι t (leaf i).gS)
    (R : ℝ) (dir : Bool) (a : Address D.I D.q) :
    upU ι ((W.sheet R dir).point a) =
      ((leaf a.1).prepare (W.placement.prep (.inl a.1) a.2)).gate js jc n d ι h := by
  refine W.placement.upU_point_eq_prepare (s := s) leaf hm (fun i => ?_) a
  obtain ⟨_, hm'⟩ := hmv i
  obtain ⟨_, hs'⟩ := hseed i
  have ht := PointLeaf.stored_gate (js := js) (jc := jc) (h := h) (x := leaf i)
    (e := e) rfl rfl hm' hs'
  have hc := paid.motion i
  rw [hm i, PointLeaf.point_def] at hc
  rw [← ht.upU_downU]
  exact Stored.of_carries hc

end SectionConjecture.LogBound.OperandSheets.Window

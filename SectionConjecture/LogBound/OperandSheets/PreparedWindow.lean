import SectionConjecture.LogBound.FullRows.PreparedLeaf
import SectionConjecture.LogBound.OperandSheets.Windows

/-!
# The prepared point leaves of a window

Bridge between the bank rows of a window (`OperandSheets.Window`) and the prepared point leaves
(`FullRows.PointLeaf.prepare`), for the H leaves of doubt 4b in #3672 (part of #2120). In a bank
row the point gate at an address is the motion of its letter followed by the preparation of the
address (`Placement.point`). If the motion of every letter is the descended point gate of a point
leaf, then the point gate at each address is the point gate of the prepared leaf, over `K` and,
after `upU`, over `qbar`. Both sheets of the window, before and after the two last actions, and
both orders have these point gates; their references, present and future ports and fills agree.

* `Placement.point_eq_mul`: the point gate is the leaf's point gate times the preparation (the
  form of a row shape with a preparation of each letter);
* `Placement.point_eq_prepare`, `Placement.upU_point_eq_prepare`: the point gate is that of the
  prepared leaf, over `K` and over `qbar`;
* `Window.sheet_point_eq_prepare`, `Window.internal_sheet_point_eq_prepare`: the same for
  `W.sheet` and `W.internal.sheet` in either order;
* `Window.internal_sheet_data`: the inherited references, ports and fills.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandSheets

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open scoped Classical

variable {L K : Type} [Fintype L] [Field K] [NumberField K] {D : Design} {M : PortLayout}
  {js jc : L} {n d : ℕ} [NeZero n] [NeZero d] {ι : K →+* qbar} {ζ : K}
  {h : IsPrimitiveRoot ζ d} {e : L → ℕ+} {s : GrowthBudget K e}

namespace Placement

variable (u : Placement D M L K) (leaf : D.I → PointLeaf n d L M.port)

/-- **The point gate of an address is the leaf's point gate times the preparation**, when the
motion of every letter is the descended point gate of its leaf. -/
theorem point_eq_mul (hm : ∀ i, u.motion i = (leaf i).point js jc n d ι h)
    (a : Address D.I D.q) :
    u.point a = (leaf a.1).point js jc n d ι h *
      glPerm (Puiseux L K) (u.prep (.inl a.1) a.2) := by
  rw [Placement.point, hm]

/-- **The point gate of an address is the point gate of the prepared leaf**: the leaf of its
letter followed by the preparation of the address (`PointLeaf.prepare_point`). -/
theorem point_eq_prepare (hm : ∀ i, u.motion i = (leaf i).point js jc n d ι h)
    (hs : ∀ i, Stored ι s ((leaf i).gate js jc n d ι h)) (a : Address D.I D.q) :
    u.point a = ((leaf a.1).prepare (u.prep (.inl a.1) a.2)).point js jc n d ι h := by
  rw [u.point_eq_mul leaf hm a, PointLeaf.prepare_point _ (hs a.1)]

/-- **Over `qbar`, the point gate of an address is the gate of the prepared leaf.** -/
theorem upU_point_eq_prepare (hm : ∀ i, u.motion i = (leaf i).point js jc n d ι h)
    (hs : ∀ i, Stored ι s ((leaf i).gate js jc n d ι h)) (a : Address D.I D.q) :
    upU ι (u.point a) = ((leaf a.1).prepare (u.prep (.inl a.1) a.2)).gate js jc n d ι h := by
  rw [u.point_eq_prepare leaf hm hs a, PointLeaf.point_def]
  exact (PointLeaf.stored_prepare _ (hs a.1)).upU_downU

end Placement

namespace Window

variable {X : Type} [Fintype X] {B : Scored.Bank X} (W : Window D B L K)
  (leaf : D.I → PointLeaf n d L B.W.gen.portLayout.port) (R : ℝ) (dir : Bool)

/-- **The point gates of the sheet of a window are those of the prepared leaves**, in either
order. -/
theorem sheet_point_eq_prepare
    (hm : ∀ i, W.placement.motion i = (leaf i).point js jc n d ι h)
    (hs : ∀ i, Stored ι s ((leaf i).gate js jc n d ι h)) (a : Address D.I D.q) :
    (W.sheet R dir).point a =
      ((leaf a.1).prepare (W.placement.prep (.inl a.1) a.2)).point js jc n d ι h :=
  W.placement.point_eq_prepare leaf hm hs a

/-- **The point gates of the internal sheet of a window are those of the prepared leaves**, in
either order: omitting the two last actions keeps the placement. -/
theorem internal_sheet_point_eq_prepare
    (hm : ∀ i, W.placement.motion i = (leaf i).point js jc n d ι h)
    (hs : ∀ i, Stored ι s ((leaf i).gate js jc n d ι h)) (a : Address D.I D.q) :
    (W.internal.sheet R dir).point a =
      ((leaf a.1).prepare (W.placement.prep (.inl a.1) a.2)).point js jc n d ι h :=
  W.placement.point_eq_prepare leaf hm hs a

/-- **The inherited data of the internal sheet**: the references are the preparations of the
reference addresses, and the present and future ports and both fills are those of the sheet. -/
theorem internal_sheet_data :
    (∀ j, (W.internal.sheet R dir).perm j = W.placement.prep (.inr j.1) j.2) ∧
      (∀ j, (W.sheet R dir).perm j = W.placement.prep (.inr j.1) j.2) ∧
      (W.internal.sheet R dir).present = (W.sheet R dir).present ∧
      (W.internal.sheet R dir).future = (W.sheet R dir).future ∧
      (W.internal.sheet R dir).C₁ = (W.sheet R dir).C₁ ∧
      (W.internal.sheet R dir).C₂ = (W.sheet R dir).C₂ :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩

end Window

end
end SectionConjecture.LogBound.OperandSheets

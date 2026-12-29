import SectionConjecture.LogBound.FullRows.PointRows
import SectionConjecture.LogBound.MarkedCatalogue.EntryGates

/-!
# Stored arithmetic points of an actual marked row

Trmark 437–483 and trmean 316–323. Check the point gates over the
algebraic numbers. The budget of the original row pays for their
descent, in the same order and with the same two fills.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SignedSamples.GateBlock

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open Schanuel.Pairing Schanuel.Circuit Pivot
open InternalSheets FullRows PriceRows
open scoped Classical

attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h o : ℕ} {M : ℝ} (g : GateBlock hk b j h o M)
  {X I J : Type} [Fintype X] {B : Scored.Bank X}
  {u v : Term (Atom I J)} {n d : ℕ} [NeZero n] [NeZero d]
  {ζ : g.K} (hζ : IsPrimitiveRoot ζ d) (js jc : g.L)

/-- The original row equality and its point budget follow from checking
the lifted gates at the given row index. -/
theorem sheet_points (i : Fin h) (row : SheetRow B u v g.L g.K)
    (hr : g.rows i = row.data) (leaf : I → PointLeaf n d g.L B.Leg)
    (he : ∀ c, upU g.ι (row.point c) = (leaf c).gate js jc n d g.ι hζ) :
    g.rows i =
      (SheetRow.ofLeaves (B := B) js jc n d g.ι hζ u v leaf row.perm row.first row.second
        row.present row.future row.hY row.C₁ row.C₂).data ∧
    ∀ c, Stored g.ι g.s ((leaf c).gate js jc n d g.ι hζ) := by
  have hb : row.data.AtMesh (units hk b j) g.N M g.s g.R := hr ▸ g.bound i
  have hp : row.point = fun c => (leaf c).point js jc n d g.ι hζ := by
    funext c
    rw [PointLeaf.point_def, ← he, downU_up]
  constructor
  · rw [hr]
    unfold SheetRow.data SheetRow.ofLeaves
    rw [hp]
  · intro c
    rw [← he]
    exact Stored.of_carries (hb.point c)

end SectionConjecture.LogBound.SignedSamples.GateBlock

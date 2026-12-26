import SectionConjecture.LogBound.MarkedCatalogue.GateDepths
import SectionConjecture.LogBound.MarkedCatalogue.GridGates

/-!
# One unstruck pair for both orders

Proof-PrescribedRows §4 and trchoice 371–421. Reverse the two
operands along with their final gates and fills. Align both sets
of scores, then apply the raw shift to the second operand of this
order. The count, depths and growth budgets survive both operations.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot
open PriceRows FullRows CostedLists PriceBounds Scales MarkedCatalogue

namespace FullRows.RowData

variable {L K : Type} [Fintype L] [Field K] [NumberField K] {e : L → ℕ+}
  {d : Level} {N M : ℝ} {s : GrowthBudget K e} {R : ℕ}
  (r : RowData L K)

/-- Both outputs refer to the same ports and the same point gates. -/
def reverse : RowData L K :=
  { r with u := r.v, v := r.u, L₁ := r.L₂, L₂ := r.L₁, C₁ := r.C₂, C₂ := r.C₁ }

omit [Fintype L] [NumberField K] in
theorem reverse_rows :
    Fintype.card (Rows r.reverse.u r.reverse.v) = Fintype.card (Rows r.u r.v) :=
  Fintype.card_congr (Equiv.sumComm _ _)

omit [Fintype L] [NumberField K] in
theorem reverse_cols :
    Fintype.card (Cols r.reverse.u r.reverse.v) = Fintype.card (Cols r.u r.v) :=
  Fintype.card_congr (Equiv.sumComm _ _)

variable {r}

theorem AtMesh.reverse (h : r.AtMesh d N M s R) :
    r.reverse.AtMesh d N M s R :=
  ⟨h.point, h.right, h.left,
    (congrArg (fun n : ℕ => (n : ℝ) + 2) r.reverse_cols).trans_le h.cols,
    h.flags, h.rad, h.flag_rad, h.dim, h.second, h.first, h.fill₂, h.fill₁,
    r.reverse_rows.le.trans h.rows⟩

end FullRows.RowData

namespace SignedSamples.GateBlock

attribute [local instance] fintype field number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h o m R : ℕ} {M δ : ℝ} {E : Envelope}
  (v : GateBlock hk b j h o M)

/-- Order both operands before the mesh strike. -/
def directed (dir : Bool) : GateBlock hk b j h o M :=
  { v with
    rows := fun i => if dir then v.rows i else (v.rows i).reverse
    bound := fun i => by
      split
      · exact v.bound i
      · exact (v.bound i).reverse }

theorem directed_rows (dir : Bool) (i : Fin h) :
    Fintype.card (Rows ((v.directed dir).rows i).u ((v.directed dir).rows i).v) =
      Fintype.card (Rows (v.rows i).u (v.rows i).v) := by
  cases dir
  · exact (v.rows i).reverse_rows
  · rfl

namespace AtPrice

variable (p : ℕ) [Fact p.Prime] (hδ : 0 < δ)
  (x : AtPrice hk b j h o (M + δ / (units hk b j).R) E R) (dir : Bool)

/-- A single rounding margin pays for both orders, before any
choice of the strike. The registered price still counts the exact
stack of rows of the original pair. -/
def compile : AtPrice hk b j h o M E R where
  block := (x.block.directed dir).rounded p hδ
  size := x.size
  exact i := (alignTerm_rows p δ _ _).trans
    ((x.block.directed_rows dir i).trans (x.exact i))

/-- The raw scores are on the grid in both orders. -/
theorem on_grid {w : ℝ} (hw : 0 < w) (hi : ∃ n : ℕ, w = n) (i : Fin h) :
    ((compile p hδ x dir).gates.rows i).OnGrid p w :=
  ((x.block.directed dir).rows i).rounded_onGrid p δ hw hi

variable {B : Band} {a s g H C₁ C₂ : ℝ}
  {c : Cutoffs κ (Flags.Amplitude.dyadic m) b j}

theorem ordinary (ho : x.block.Ordinary H s g C₁ C₂ c) :
    (compile p hδ x dir).block.Ordinary H s g C₁ C₂ c := by
  obtain ⟨u, w, d, h, hd, hs, ht⟩ := ho
  exact ⟨u, w, d, ⟨h.count, h.budget, h.moving, h.remaining⟩, hd, hs, ht⟩

theorem lead (ho : x.block.Lead B a s g C₁ C₂ c) :
    (compile p hδ x dir).block.Lead B a s g C₁ C₂ c := by
  obtain ⟨u, w, d, time, h, hd, hs, ht, ht₁, ht₂⟩ := ho
  exact ⟨u, w, d, time, ⟨h.count, h.budget, h.moving, h.remaining⟩, hd, hs, ht, ht₁, ht₂⟩

end AtPrice
end SignedSamples.GateBlock
end
end SectionConjecture.LogBound

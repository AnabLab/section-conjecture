import SectionConjecture.LogBound.FullRows.Test
import SectionConjecture.LogBound.Pivot.Minor
import SectionConjecture.LogBound.Pivot.Shear

/-!
# The full row of two compiled expressions

Lemma 22.2 (`lem:pivot`), proof, and (22.3) (`eq:actionmatrix`). Two
operands are finite expressions in joins and meets of shifted leaves
(Lemma 22.1, `lem:compile5`), compiled once over `ℚ` (`Pivot.Branch.compile`).
The rows are the internal equations of each operand followed by its output
(`none`). The original columns are the leaves, gated by the invertible leaf
gates. The last gates act on the two outputs, the shear adds `Q Π₂` times
the second output to the first, and the two fill columns carry `Π_{1,>}`
and `Π₂ + Π_{2,>}` on the outputs, as in the matrix `D` of the proof.

The leaf gates, last gates, the permutation and the projections are
parameters here: any matrices of Puiseux series on the ports of one modem.
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot Matrix
open scoped Classical

variable {M : PortLayout} {L K α : Type} [Field K] [CharZero K]
  (u v : Term α)

/-- The stacked row blocks: equations and output of each operand. -/
abbrev Rows : Type := Option (Branch.compile u).E ⊕ Option (Branch.compile v).E

/-- The original columns: the leaves of both operands. -/
abbrev Cols : Type := (Branch.compile u).L ⊕ (Branch.compile v).L

/-- The two fill columns, for the copies of the upper baselines. -/
abbrev Fills : Type := Bool

variable {u v}

/-- The leaf gate on each original column, read from the label of its leaf. -/
def leafGates (gate : α → (Block M L K)ˣ) : Cols u v → (Block M L K)ˣ :=
  Sum.elim (fun l => gate ((Branch.compile u).label l).1)
    (fun l => gate ((Branch.compile v).label l).1)

variable (u v) in
/-- The gated frame `(C ⊗ 1) V`, with the scalar pivot minor chosen once
over `ℚ` for each operand. -/
def frame (gate : α → (Block M L K)ˣ) : Frame (Block M L K) (Rows u v) (Cols u v) :=
  (((Branch.compile u).operands (Branch.compile v)).map
    (algebraMap ℚ (Puiseux L K))).gated (leafGates gate)

/-- The output row of the first operand. -/
abbrev out₁ : Rows u v := .inl none

/-- The output row of the second operand. -/
abbrev out₂ : Rows u v := .inr none

theorem out₁_ne_out₂ : (out₁ : Rows u v) ≠ out₂ := Sum.inl_ne_inr

variable (u v) in
/-- The last gates: `L₁` and `L₂` on the two outputs, the identity on
all internal equations. -/
def lastGates (L₁ L₂ : (Block M L K)ˣ) : (Matrix (Rows u v) (Rows u v) (Block M L K))ˣ :=
  gates (Sum.elim (Option.elim · L₁ fun _ => 1) (Option.elim · L₂ fun _ => 1))

variable (u v) in
/-- The shear for the sign `ε`: add `Q Π₂` times the second output to the
first for the positive sign, nothing for the negative sign. -/
def shearOf (ε : Bool) (qProj : Block M L K) : (Matrix (Rows u v) (Rows u v) (Block M L K))ˣ :=
  if ε then shear out₁ out₂ out₁_ne_out₂ qProj else 1

variable (u v) in
/-- The fills: `Π_{1,>}` on the first output in the first fill column and
`Π₂ + Π_{2,>}` on the second output in the second fill column. -/
def fills (fill₁ fill₂ : Block M L K) : Matrix (Rows u v) Fills (Block M L K) :=
  Matrix.of fun r b =>
    match r, b with
    | .inl none, false => fill₁
    | .inr none, true => fill₂
    | _, _ => 0

variable (u v) in
/-- The row test of the full row (22.3) for the sign `ε`, with identity
pivots on the selected leaves and the given column scores. -/
def row (gate : α → (Block M L K)ˣ) (L₁ L₂ : (Block M L K)ˣ) (qProj fill₁ fill₂ : Block M L K)
    (ε : Bool) {Y : Finset ℝ} (hY : Y.Nonempty) (score : Cols u v ⊕ Fills → ℝ) :
    Test M Y (Rows u v) (Cols u v ⊕ Fills) L K :=
  test (frame u v gate) (lastGates u v L₁ L₂) (shearOf u v ε qProj) (fills u v fill₁ fill₂) hY score

variable (gate : α → (Block M L K)ˣ) (L₁ L₂ L₁' L₂' : (Block M L K)ˣ)
  (qProj qProj' fill₁ fill₂ : Block M L K) {Y : Finset ℝ} (hY : Y.Nonempty)
  (score : Cols u v ⊕ Fills → ℝ)

/-- In the negative row the last gates and `Q` are absent (Lemma 22.2). -/
theorem row_false_block :
    (row u v gate L₁ L₂ qProj fill₁ fill₂ false hY score).block =
      (row u v gate L₁' L₂' qProj' fill₁ fill₂ false hY score).block := by
  funext i c
  simp only [row, shearOf, Bool.false_eq_true, ↓reduceIte, test_block, Frame.minus]

/-- Both signs have the same identity pivot columns. -/
theorem row_pivot (ε ε' : Bool) :
    (row u v gate L₁ L₂ qProj fill₁ fill₂ ε hY score).pivot =
      (row u v gate L₁' L₂' qProj' fill₁ fill₂ ε' hY score).pivot := rfl

/-- The number of stacked row blocks is at most the total number of leaves. -/
theorem card_rows : Fintype.card (Rows u v) ≤ u.size + v.size :=
  Branch.row_bound u v

end
end SectionConjecture.LogBound.FullRows

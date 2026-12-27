import SectionConjecture.LogBound.LeafColumns.Block
import SectionConjecture.LogBound.LeafColumns.Diagonal

/-!
# The full block-diagonal gate of a leaf

Trwindow 209–221. The blocks are the same one-phase motions that
define the columns. The inverse uses their stored inverse matrices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafColumns

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open HodgeBounds VolumeComparison Groups Matrix LeafPlacement
open scoped Alphabet Kronecker

open Filter Topology HodgeBounds.FourierGates LeafGates

variable {ι : Type} {F : Pod ι} {X Y : Safe F.C.mood}
open OAI.Analysis.MatrixNorm

namespace Tracks

variable {f : (ι → Spin) → Mov X X} (h : Tracks F f)
    (J : Reg ι) (z : ∀ i, J i → Spin)

/-- Assemble all phases of the sampling register on every page. -/
def array : Mov (F.safe J ◇ X) (F.safe J ◇ X) where
  mat i := rowBlockDiagonal fun j => (f fun _ => z i j).mat i
  back i := rowBlockDiagonal fun j => (f fun _ => z i j).back i
  forward i := by
    rw [← rowBlockDiagonal_mul]
    simp only [Twist.forward, rowBlockDiagonal_one]
  backward i := by
    rw [← rowBlockDiagonal_mul]
    simp only [Twist.backward, rowBlockDiagonal_one]
  field := InMats.top
  field' := InMats.top
  bounded := limited (F := F) (X := X) J (fun i j => (f fun _ => z i j).mat i)
    fun j => (h.diagonal (fun i => z i (j i))).bounded
  bounded' := limited (F := F) (X := X) J (fun i j => (f fun _ => z i j).back i)
    fun j => (h.diagonal (fun i => z i (j i))).bounded'

theorem array_flat : (h.array J z).Flat := by
  apply Mov.flat_of_det
  filter_upwards [h] with i hi
  exact det_block (fun j => (f fun _ => z i j).mat i) fun j => (hi fun _ => z i j).2.2

variable [OperatorBounds]

/-- The admissible gate to use on the belt register. -/
def belt : F.safe J ◇ X ⇝ F.safe J ◇ X :=
  (h.array J z).toAdmissibleGate (h.array_flat J z)

theorem belt_mat (i : ι) :
    (h.belt J z).mat i = rowBlockDiagonal fun j => (h.gate (fun _ => z i j)).mat i := rfl

theorem belt_back (i : ι) :
    (h.belt J z).back i = rowBlockDiagonal fun j => (h.gate (fun _ => z i j)).back i := rfl

end Tracks

end
end SectionConjecture.LogBound.LeafColumns

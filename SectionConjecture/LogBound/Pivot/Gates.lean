import SectionConjecture.LogBound.Pivot.Reduction
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Fixed scalar inverse and separate leaf gates

Lemma 22.2 (`lem:pivot`) and (22.3). Incorporating the leaf
gates into the original columns uses the fixed scalar minor of C.
Its inverse and the individual inverse gates suffice.
-/

open Matrix

namespace SectionConjecture.LogBound.Pivot

noncomputable section

variable {I J X K : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [CommRing K]

/-- Apply separately invertible gates to the selected columns. -/
def gates {R : Type} [Ring R] (V : I → Rˣ) : (Matrix I I R)ˣ where
  val := diagonal fun i => (V i).val
  inv := diagonal fun i => (V i).inv
  val_inv := by simp [diagonal_mul_diagonal]
  inv_val := by simp [diagonal_mul_diagonal]

namespace Frame

variable (F : Frame K I J) (V : J → (Matrix X X K)ˣ)

/-- Lift the fixed scalar pivot minor and incorporate the selected
leaf gates, retaining exactly the same column indices. -/
def gated : Frame (Matrix X X K) I J where
  A := Matrix.of fun i j => F.A i j • (V j).val
  j := F.j
  Q := Units.map (Matrix.scalar X).mapMatrix.toMonoidHom F.Q * gates (V ∘ F.j)
  selected := by
    ext i j x y
    change (F.A i (F.j j) • (V (F.j j)).val) x y =
      (F.Q.val.map (Matrix.scalar X) * diagonal fun j => (V (F.j j)).val) i j x y
    rw [mul_diagonal, Matrix.map_apply, scalar_apply, diagonal_mul, ← F.selected]
    rfl

/-- Inverting the pivot uses only the chosen scalar inverse and
the inverse leaf gates at those fixed indices. -/
theorem inverse (i j : I) :
    (F.gated V).Q.inv i j = F.Q.inv i j • (V (F.j i)).inv := by
  change ((diagonal fun i => (V (F.j i)).inv) * F.Q.inv.map (Matrix.scalar X)) i j = _
  rw [diagonal_mul, Matrix.map_apply, scalar_apply]
  ext x y
  rw [mul_diagonal, mul_comm]
  rfl

end Frame

end
end SectionConjecture.LogBound.Pivot

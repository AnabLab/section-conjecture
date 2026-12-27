import SectionConjecture.LogBound.SeedEstimates.MovingDiagram

/-!
# One named system after changing the lattice of the moving sum

Trmark 7–18, 188–220, 345–346. This concerns the arithmetic transport.
The producer supplies the adjusted named system and must identify its
change of lattice with the change used in the table.
The change of weight-adapted Betti coordinates, the determinant bounds,
and the saturated restriction and free quotient are separate obligations.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability Transport
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems

variable {R P ι N : Type} [CommRing R] [Finite ι] [Tangent.Current]
  {H : Hall} {size : N → Type} [∀ n, Fintype (size n)] [∀ n, DecidableEq (size n)]

/-- The original ordered frames are used only on the source of the change.
A single name in the family of integral systems designates the adjusted
sum. The change of lattice may mix the summands and may differ at the
two endpoint markings as in #3895. A constant matrix is allowed. -/
structure Bare.Adjustment (D : Bare R P ι) (j : P → EmbeddingReturn H)
    (X : ∀ n, ArithmeticSystem 2 H (size n)) (name : N) where
  base : H.A →+* R
  atMark : ∀ p, (D.φ p).comp base = H.eval (j p).y
  original : ArithmeticSystem 2 H D.root.n
  before : ∀ p, (D.root.shot p).tr = (j p).move original
  integral : (X name).Integral
  change : H.Mark → Matrix (size name) D.root.n ℚ_[2]
  bijective : ∀ s, Function.Bijective (change s).mulVec
  intertwine : ∀ s t r, ((X name).tr s t r).val * change s =
    change t * (original.tr s t r).val

namespace Bare.Adjustment

variable {D : Bare R P ι} {j : P → EmbeddingReturn H}
  {X : ∀ n, ArithmeticSystem 2 H (size n)} {name : N}

/-- The sole position in the moving part of the frame tuple. -/
def order (I : Type) : I ≃ Σ _ : Unit, I where
  toFun i := ⟨(), i⟩
  invFun v := v.2
  left_inv _ := rfl
  right_inv v := by cases v; rfl

/-- Target for the `blocks` hypothesis of `LevelFactors.route_frame` at a
marked return, assuming the issued smooth motion uses the indicated lattice
change on the original moving sum. Cancellation uses the matrix at the
source marking `(j p).x`. The separate reset also needs regularity and the
chosen frame torsor at sufficient depth. -/
def Single (a : D.Adjustment j X name) : Prop :=
  ∀ (p : P) (Y : Smooth (size name)),
    Y.m.val * a.change (j p).x = a.change (j p).y * (D.root.shot p).tr.val →
    Y.m.val = (blockDiagonal' (fun _ : Unit =>
      ((X name).tr (j p).x (j p).y (j p).route).val)).submatrix
        (order (size name)) (order (size name))

end Bare.Adjustment

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

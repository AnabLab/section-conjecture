import SectionConjecture.LogBound.PolynomialFrames.Output

/-!
# One action on all copies of a shorter output

Sections 18 and 20. Work with the output degree of the
manuscript, before inserting it into a larger space.
-/

namespace SectionConjecture.LogBound.PolynomialFrames

noncomputable section

open OAI.NumberTheory.Transcendence PolyAction MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {A I : Type} [CommRing A] [Fintype I] [DecidableEq I]
  (s : Shape) (h : 1 < s.D) (y : s.Y)

open Matrix TorusActions PolynomialCopies
variable (x : s.S → A) (D : I → s.Pin → A)

variable {Q : Type} [Fintype Q] [DecidableEq Q] {d : ℕ} (χ : Aˣ)

/-- Translation of one output, with the actual polynomial degree cutoff. -/
def centre (d : ℕ) (v : Q → A) : AddAut (Mon Q d → A) where
  toFun z := center d v *ᵥ z
  invFun z := center d (-v) *ᵥ z
  left_inv z := by
    simp only [mulVec_mulVec, ← center_add, neg_add_cancel, center_zero, one_mulVec]
  right_inv z := by
    simp only [mulVec_mulVec, ← center_add, add_neg_cancel, center_zero, one_mulVec]
  map_add' _ _ := mulVec_add ..

/-- Multiplication by a fixed unit. -/
def factor : AddAut A where
  toFun a := χ.val * a
  invFun a := χ⁻¹.val * a
  left_inv a := by simp only [← mul_assoc, Units.inv_mul, one_mul]
  right_inv a := by simp only [← mul_assoc, Units.mul_inv, one_mul]
  map_add' _ _ := mul_add ..

/-- Change of roots followed by a common change of generator,
on a single output polynomial. -/
def column (d : ℕ) (v : Q → A) : AddAut (Mon Q d → A) :=
  (centre d v).trans (AddEquiv.piCongrRight fun j => factor (χ ^ j.val.degree))

/-- On the formal polynomial the action is the original affine
substitution with no additional twist. -/
theorem equation (v : Q → A) (z : Mon Q d → A) :
    fromCoeffs (column χ d v z) =
      aeval (toric χ.val v) (fromCoeffs z) := by
  rw [substitute, ← fromCoeffs_center, stretch_coeffs]
  exact congrArg fromCoeffs (funext fun j =>
    congrArg (· * (center d v *ᵥ z) j) (Units.val_pow_eq_pow_val χ j.val.degree))

end
end SectionConjecture.LogBound.PolynomialFrames

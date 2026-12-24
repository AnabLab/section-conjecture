import SectionConjecture.LogBound.PolynomialFrames.Column

/-!
# Padding and the change on both output columns

Equation (17.1) and §18. One column per output label. Padded
top coefficients remain zero at the new roots and generator.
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

/-- Place a family of smaller outputs in the common shape. -/
def pad (z : s.O → Mon s.Q d → A) : s.Out → A :=
  fun j => coeffVec s.R (fromCoeffs (z j.1)) j.2

/-- Exact polynomial interpretation of each output position. -/
theorem padded (z : s.O → Mon s.Q d → A) (hd : d ≤ s.R) (o : s.O) :
    s.outPoly (pad s z) o = fromCoeffs (z o) := by
  have he : pad s z ∘ Prod.mk o = coeffVec s.R (fromCoeffs (z o)) := by
    funext i
    rfl
  rw [Shape.outPoly, he]
  exact fromCoeffs_coeffVec ((totalDegree_fromCoeffs (z o)).trans hd)

/-- The strict truncation holds on every original output. -/
theorem trimmed (z : s.O → Mon s.Q d → A) (hd : d < s.R) :
    Short s (pad s z) := by
  intro o
  rw [padded s z hd.le]
  exact (totalDegree_fromCoeffs _).trans_lt hd

/-- The same affine change occurs in each output. -/
theorem read_output (v : s.Q → A) (z : s.Out → A) (o : s.O) :
    s.outPoly (output s χ v z) o = aeval (toric χ.val v) (s.outPoly z o) := by
  rw [substitute, ← s.outPoly_outMat, Shape.outPoly, Shape.outPoly, stretch_coeffs]
  exact congrArg fromCoeffs (funext fun _ => rfl)

/-- Both lists use exactly the same action on their original
polynomial outputs, even when their scalar input lists differ. -/
theorem compatible (v : s.Q → A) (z : s.O → Mon s.Q d → A) (hd : d ≤ s.R) :
    output s χ v (pad s z) = pad s fun o => column χ d v (z o) := by
  apply s.out_ext
  intro o
  rw [read_output, padded s z hd, padded s _ hd, equation]

end
end SectionConjecture.LogBound.PolynomialFrames

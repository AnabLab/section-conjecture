import SectionConjecture.LogBound.PolynomialFrames.Substitution

/-!
# Simultaneous transformation of all polynomial inputs

Section 18 and Addendum `prop:L202` (2). The input of a single
pinned matrix transforms as all the original polynomials at once.
-/

namespace SectionConjecture.LogBound.PolynomialFrames

noncomputable section

open OAI.NumberTheory.Transcendence PolyAction MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {A I : Type} [CommRing A] [Fintype I] [DecidableEq I]
  (s : Shape) (h : 1 < s.D) (y : s.Y)

open Matrix TorusActions PolynomialCopies
variable (x : s.S → A) (D : I → s.Pin → A)

variable (χ : Aˣ) (v : s.Q → A)

/-- Individual polynomial changes on the original inputs, with the
original offset s.D. -/
def pins (i : I) : s.Pin → A := pin s χ v (D i)

/-- A scalar is scaled by the indicated power. -/
def factors (j : s.S) : A := χ.val ^ s.index j * x j

/-- The pinned change on a single larger input is exactly the
simultaneous change on all original D inputs and scalar columns. -/
theorem translated :
    input (model s h y I) χ v (inputs s h y x D) =
      inputs s h y (factors s x χ) (pins s D χ v) := by
  apply Shape.in_ext
  · intro j
    rw [TorusActions.scalar, corner, corner]
    rfl
  rw [TorusActions.polynomial, polynomial_input, polynomial_input]
  refine (exponent y χ.val (v ∘ s.sel) (fun i => fromCoeffs (D i)) s.D s.D_pos).trans ?_
  exact congrArg (PolynomialCopies.join y) (funext fun i =>
    (formula s χ v (D i)).symm)

end
end SectionConjecture.LogBound.PolynomialFrames

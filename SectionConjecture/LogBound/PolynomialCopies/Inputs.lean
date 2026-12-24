import SectionConjecture.LogBound.PolynomialCopies.Multipliers
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagOperators

/-!
# The full input in the pinned polynomial model

Equation `eq:extension` and §18. Work directly on the scalar
and polynomial entries of the operator used by the pinned matrices.
-/

namespace SectionConjecture.LogBound.PolynomialCopies

noncomputable section

open OAI.NumberTheory.Transcendence PolyAction MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {A I : Type} [CommRing A] [Fintype I] [DecidableEq I]
  (s : Shape) (h : 1 < s.D) (y : s.Y)

variable (p : s.O → s.S → MonomialWeights s.Q) (w : s.O → I → MonomialWeights s.Q)

open Matrix
variable (x : s.S → A) (D : I → s.Pin → A)

/-- A single input vector with all the scalar entries and all D blocks. -/
def inputs : (model s h y I).In → A := Sum.elim x (pack y D)

/-- Its polynomial is exactly the prescribed sum in the formal variables. -/
theorem polynomial_input :
    (model s h y I).inPoly (inputs s h y x D) = join y fun i => fromCoeffs (D i) :=
  expand y D

/-- The input vector determines all of the original variables. -/
theorem identify {x' : s.S → A} {D' : I → s.Pin → A} :
    inputs s h y x D = inputs s h y x' D' ↔ x = x' ∧ D = D' := by
  constructor
  · intro he
    exact ⟨funext fun j => congrFun he (.inl j),
      faithful y (funext fun j => congrFun he (.inr j))⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The actual matrix of additions reads every multiplier, including
the polynomial inputs, at the original polylogarithm order. -/
theorem effect (f : ℕ → MonomialWeights s.Q → MvPolynomial s.Q A)
    (hf : ∀ r, f r 0 = 0) (o : s.O) :
    (model s h y I).applyOp (response s h y p w f) o (inputs s h y x D) =
      (∑ j, C (x j) * f (s.index j) (p o j)) +
      ∑ i, f s.D (w o i) * rename s.sel (fromCoeffs (D i)) := by
  rw [Shape.applyOp, polynomial_input, apply_response s h y p w f hf]
  rfl

end
end SectionConjecture.LogBound.PolynomialCopies

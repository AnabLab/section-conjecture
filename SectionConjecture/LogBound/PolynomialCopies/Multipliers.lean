import SectionConjecture.LogBound.PolynomialCopies.Code

/-!
# The multiplier on each original input

Sections 16 and 18 (`sec:merge`, `sec:code4`). Verify this
for any response to a tape at a specified order, so that it
applies to the analytic flag and to the finite monodromies.
-/

namespace SectionConjecture.LogBound.PolynomialCopies

noncomputable section

open OAI.NumberTheory.Transcendence PolyAction MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {A I : Type} [CommRing A] [Fintype I] [DecidableEq I]
  (s : Shape) (h : 1 < s.D) (y : s.Y)

variable (p : s.O → s.S → MonomialWeights s.Q) (w : s.O → I → MonomialWeights s.Q)

variable (f : ℕ → MonomialWeights s.Q → MvPolynomial s.Q A)

/-- Lift the enlarged tape in the actual order prescribed by its index. -/
def response : (model s h y I).Lifts A :=
  fun o j => f ((model s h y I).level j) (code s h y p w o j)

/-- No mixing on the scalar inputs. -/
theorem scalar_response (o : s.O) (j : s.S) :
    (model s h y I).spoke (response s h y p w f) o (.inl j) = f (s.index j) (p o j) := rfl

/-- All the polynomial inputs have the old order. Their multipliers
are added into the same output. -/
theorem apply_response (hf : ∀ r, f r 0 = 0) (o : s.O) (P : I → MvPolynomial s.Y A) :
    (model s h y I).polyOp (response s h y p w f) o (join y P) =
      ∑ i, f s.D (w o i) * rename s.sel (P i) := by
  have hs : Supported s h y (response s h y p w f) := by
    intro a j hj
    rw [response, inactive s h y p w a j hj, hf]
  rw [evaluate s h y hs]
  exact Finset.sum_congr rfl fun i _ => by rw [response, polynomial, order]

end
end SectionConjecture.LogBound.PolynomialCopies

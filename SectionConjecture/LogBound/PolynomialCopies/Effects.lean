import SectionConjecture.LogBound.PolynomialCopies.Inputs

/-!
# Complex Taylor lifts and arithmetic sheet changes

Sections 16 and 18 (`sec:merge`, `sec:code4`). The same tape
and the same input packing work on both sides. We compare the
actual matrix entries before a choice of branch or sampling.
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

/-- On the complex side the larger polynomial input gives the
sum of the separate Taylor multipliers into each output. -/
theorem complex_effect (z : s.S → ℂ) (B : I → s.Pin → ℂ) (ℓ : s.Q → ℂ) (j : s.Out) :
    ((model s h y I).cross ((model s h y I).lifts (code s h y p w) ℓ) *ᵥ
      inputs s h y z B) j =
    coeff j.2.val
      ((∑ a, C (z a) * lift (s.index a) (p j.1 a) ℓ) +
      ∑ i, lift s.D (w j.1 i) ℓ * rename s.sel (fromCoeffs (B i))) := by
  rw [Shape.cross_mulVec]
  exact congrArg (coeff j.2.val) (effect s h y p w z B (fun r t => lift r t ℓ)
    (fun r => by simp [lift, qLift]) j.1)

/-- The action on a sheet at an arbitrary modulus. All the original
terms enter the very same coefficient, with their original orders. -/
theorem sheet_effect (a : s.Q →₀ ℕ) (b : A) (j : s.Out) :
    ((model s h y I).cross ((model s h y I).res (code s h y p w) a b) *ᵥ
      inputs s h y x D) j =
    coeff j.2.val
      ((∑ l, C (x l) * (C (↑((p j.1 l).coeff a) : A) *
        (dot a X - C b) ^ (s.index l - 1))) +
      ∑ i, C (↑((w j.1 i).coeff a) : A) * (dot a X - C b) ^ (s.D - 1) *
        rename s.sel (fromCoeffs (D i))) := by
  rw [Shape.cross_mulVec]
  exact congrArg (coeff j.2.val) (effect s h y p w x D (fun r t =>
    C (↑(t.coeff a) : A) * (dot a X - C b) ^ (r - 1)) (fun _ => by simp) j.1)

end
end SectionConjecture.LogBound.PolynomialCopies

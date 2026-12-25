import SectionConjecture.LogBound.PolynomialCopies.Output

/-!
# Both matrices preserve the actual register

Sections 16 and 18 (`sec:merge`, `sec:code4`). The larger
ambient frame is a device to give simultaneous coordinates.
Both directions preserve exactly the original inputs with
the output below the requested cutoff.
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

variable {F : (model s h y I).Lifts A} {u : (model s h y I).Wire → A}

/-- The image with arbitrary scalars, the prescribed family of
inputs and exactly the output polynomials of degree less than s.R. -/
def Inside (I : Type) [Fintype I] [DecidableEq I] (u : (model s h y I).Wire → A) : Prop :=
  ∃ x D z, Short s z ∧ u = entries s h y x D z

/-- Inverse frame transport preserves the image. -/
theorem back (v : s.Q → A) (hF : (model s h y I).Low F) (hu : Inside s h y I u) :
    Inside s h y I (((model s h y I).model v F)⁻¹.val *ᵥ u) := by
  rcases hu with ⟨x, D, z, hz, rfl⟩
  rw [inverse]
  exact ⟨_, _, _, short_add s h y x _ _ hF (short_centres s z (-v) hz), rfl⟩

/-- In both directions the restriction is exact. -/
theorem stable (v : s.Q → A) (hF : (model s h y I).Low F) :
    Inside s h y I (((model s h y I).model v F).val *ᵥ u) ↔ Inside s h y I u := by
  constructor
  · intro hz
    have ht := back s h y v hF hz
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec] at ht
    exact ht
  · intro hu
    have ht := back s h y (-v) (hF.shift (-v)).neg hu
    rw [← hF.inv_model_eq, inv_inv] at ht
    exact ht

/-- In particular, the pinned complex flag restricts on the nose. -/
theorem flag (ℓ : s.Q → ℂ) (z : (model s h y I).Wire → ℂ) :
    Inside s h y I (((model s h y I).flag (code s h y p w) ℓ).val *ᵥ z) ↔ Inside s h y I z :=
  stable s h y ℓ (Shape.low_lifts _ _ _)

end
end SectionConjecture.LogBound.PolynomialCopies

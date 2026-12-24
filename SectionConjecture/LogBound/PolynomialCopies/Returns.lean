import SectionConjecture.LogBound.PolynomialCopies.Image
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Monodromy

/-!
# Restriction of the finite return groups

Sections 18 and 20 (`sec:code4`, `sec:mark5`). The packed
register is stable for all elements of the pinned group. A
combined correction may use arbitrary sheet coefficients.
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

/-- The stabilizer of the original register in the general linear group
of the larger model. -/
def keep (I A : Type) [Fintype I] [DecidableEq I] [CommRing A] :
    Subgroup (GL (model s h y I).Wire A) where
  carrier := {g | ∀ u, Inside s h y I (g.val *ᵥ u) ↔ Inside s h y I u}
  one_mem' u := by rw [Units.val_one, one_mulVec]
  mul_mem' {g k} hg hk u := by rw [Units.val_mul, ← mulVec_mulVec, hg, hk]
  inv_mem' {g} hg u := by
    have he := hg (g⁻¹.val *ᵥ u)
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at he
    exact he.symm

/-- All translations and shears with the indicated degree bound
preserve the submodule in both directions. -/
theorem kept (v : s.Q → A) {F : (model s h y I).Lifts A}
    (hF : (model s h y I).Low F) :
    (model s h y I).model v F ∈ keep s h y I A :=
  fun _ => stable s h y v hF

/-- Restriction to the original registers is valid for the entire
generated group on each axis. This also treats the empty tape. -/
theorem returns [Fintype A] (i : s.Q) (c : (model s h y I).Code) :
    (model s h y I).returns c i A ≤ keep s h y I A := by
  apply Shape.returns_le
  · intro d
    simpa only [Shape.model_zero] using
      kept s h y (Pi.single i d) ((model s h y I).low_zero (A := A))
  · intro δ
    have he := kept s h y 0 ((model s h y I).low_headwind c i δ).neg
    simpa only [Shape.model, neg_neg, Shape.trans_zero, one_mul, Shape.G] using he

end
end SectionConjecture.LogBound.PolynomialCopies

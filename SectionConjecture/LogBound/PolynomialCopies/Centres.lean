import SectionConjecture.LogBound.PolynomialCopies.Inputs
import SectionConjecture.LogBound.PolynomialCopies.Substitution

/-!
# Translations preserve the original family of inputs

Sections 16 and 18. The single shape acts on the original
input registers in the formal bases, over any coefficient ring.
No surjectivity of a change on a quotient basis is used.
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

/-- Apply the ordinary change of centres to each original input separately. -/
def recenter (v : s.Q → A) (i : I) : s.Pin → A :=
  center s.d (v ∘ s.sel) *ᵥ D i

/-- The large polynomial changes by the translation with the
repeated entries. -/
theorem translated (v : s.Q → A) :
    translate (-(v ∘ (model s h y I).sel)) (join y fun i => fromCoeffs (D i)) =
      join y fun i => fromCoeffs (recenter s D v i) := by
  refine (shift y (-(v ∘ s.sel)) (fun i => fromCoeffs (D i))).trans ?_
  exact congrArg (join y) (funext fun i => (fromCoeffs_center _ (D i)).symm)

/-- Test equality at the input transform by its scalar and formal
polynomial components. -/
theorem change_input (v : s.Q → A) (a b : s.In → A)
    (hs : ∀ j, a (.inl j) = b (.inl j))
    (ht : translate (-(v ∘ s.sel)) (s.inPoly a) = s.inPoly b) :
    s.inMat v *ᵥ a = b :=
  s.in_ext (fun j => (s.inMat_mulVec_inl v a j).trans (hs j))
    ((s.inPoly_inMat v a).trans ht)

/-- The scalar positions. -/
theorem corner (j : s.S) : inputs s h y x D (.inl j) = x j := rfl

/-- The pinned change of basis preserves the packed submodule
with exactly the original translations. -/
theorem centres (v : s.Q → A) :
    (model s h y I).inMat v *ᵥ inputs s h y x D =
      inputs s h y x (recenter s D v) :=
  change_input (model s h y I) v _ _
    (fun j => (corner s h y x D j).trans (corner s h y x (recenter s D v) j).symm)
    ((congrArg (translate (-(v ∘ (model s h y I).sel))) (polynomial_input s h y x D)).trans
      ((translated s h y D v).trans (polynomial_input s h y x (recenter s D v)).symm))

omit [Fintype I] [DecidableEq I] in
/-- Inverse translations recover the input tuple in every original block. -/
theorem recover (v : s.Q → A) :
    recenter s (recenter s D v) (-v) = D := by
  funext i
  rw [recenter, recenter, mulVec_mulVec, ← center_add,
    show (-v) ∘ s.sel + v ∘ s.sel = 0 by funext j; exact neg_add_cancel (v (s.sel j)), center_zero,
    one_mulVec]

end
end SectionConjecture.LogBound.PolynomialCopies

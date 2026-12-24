import SectionConjecture.LogBound.ShortTranslations.Basis

/-!
# Affine changes with the displacement in common coordinates

Addendum `lem:affine` and `prop:L202`. With the common root equal to the split root plus c in the chosen basis, the substitution is UZ+c.
-/

namespace SectionConjecture.LogBound.ShortTranslations

noncomputable section

open Ranks DigitBlocks
variable {h d b l w : ℕ}
open MvPolynomial

variable {R : Type} [CommRing R]

variable (U V : Matrix (Fin h) (Fin h) R) (c : Fin h → R)

/-- Coordinates of the substitution on the polynomial ring. -/
def affine : Fin h → MvPolynomial (Fin h) R :=
  ((C.mapMatrix U).mulVec X) + (C ∘ c)

/-- Substitute the inverse linear part after subtracting the
displacement. -/
def back : Fin h → MvPolynomial (Fin h) R :=
  (C.mapMatrix V).mulVec (X - (C ∘ c))

/-- Each coordinate has degree at most one. -/
theorem affine_degree (i : Fin h) : (affine U c i).totalDegree ≤ 1 := by
  unfold affine
  rw [Pi.add_apply]
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  unfold Matrix.mulVec dotProduct
  refine totalDegree_finsetSum_le fun j _ => ?_
  change (C (U i j) * X j : MvPolynomial (Fin h) R).totalDegree ≤ 1
  rw [← smul_eq_C_mul]
  exact (totalDegree_smul_le _ _).trans (variable_degree j)

/-- At zero the displacement has the positive sign, independently
of the invertible linear part. -/
theorem at_zero (i : Fin h) : eval 0 (affine U c i) = c i := by
  simp [affine, Matrix.mulVec, dotProduct]

/-- Substituting twice undoes the change of variables at the
level of formal polynomials. -/
theorem back_affine (hinv : U * V = 1) (i : Fin h) :
    aeval (back V c) (affine U c i) = X i := by
  have e : aeval (back V c) (affine U c i) =
      (C.mapMatrix U).mulVec (back V c) i + C (c i) := by
    simp [affine, Matrix.mulVec, dotProduct, algebraMap_eq]
  rw [e, back, Matrix.mulVec_mulVec, ← map_mul, hinv, map_one, Matrix.one_mulVec,
    Pi.sub_apply, Function.comp_apply, sub_add_cancel]

/-- Pointwise equality on the variables gives a left inverse
on the entire polynomial ring. -/
theorem injective (hinv : U * V = 1) :
    Function.Injective (aeval (R := R) (affine U c)) := by
  have e : (aeval (back V c)).comp (aeval (R := R) (affine U c)) =
      AlgHom.id R (MvPolynomial (Fin h) R) :=
    algHom_ext fun i => by rw [AlgHom.comp_apply, aeval_X]; exact back_affine U V c hinv i
  exact (show Function.LeftInverse (aeval (back V c)) (aeval (R := R) (affine U c)) from
    fun x => DFunLike.congr_fun e x).injective

/-- Read the new constant by evaluating the old polynomial on
the common displacement. -/
theorem constant_affine (P : MvPolynomial (Fin h) R) :
    eval 0 (aeval (affine U c) P) = eval c P := by
  have e : (aeval (R := R) (0 : Fin h → R)).comp (aeval (R := R) (affine U c)) =
      aeval (R := R) c := algHom_ext fun i => by
    rw [AlgHom.comp_apply, aeval_X, aeval_X, aeval_eq_eval]
    exact at_zero U c i
  simpa only [AlgHom.comp_apply, aeval_eq_eval] using DFunLike.congr_fun e P

end
end SectionConjecture.LogBound.ShortTranslations

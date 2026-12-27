import SectionConjecture.LogBound.JointPlan.Centres.Lift.Marking
import SectionConjecture.LogBound.ShortTranslations.Affine

/-!
# Relative period coordinates at the two centres

Trperiod 1050–1096. On the slice where the boundary coordinate
is one, the absolute linear forms acquire constants. The constants
can differ between the two charts. Only the linear part enters
complex conjugation on the associated graded.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.PeriodMarking

noncomputable section

open MvPolynomial ShortTranslations
open scoped ComplexConjugate

variable {h : ℕ}
  (U V : Matrix (Fin h) (Fin h) ℂ) (c : Fin h → ℂ)

private theorem affine_back (hvu : V * U = 1) (i : Fin h) :
    aeval (affine U c) (back V c i) = X i := by
  have he : aeval (affine U c) (back V c i) =
      (C.mapMatrix V).mulVec (affine U c - C ∘ c) i := by
    simp [back, Matrix.mulVec, dotProduct, algebraMap_eq]
  rw [he, affine, add_sub_cancel_right, Matrix.mulVec_mulVec, ← map_mul, hvu, map_one,
    Matrix.one_mulVec]

variable {U V}

/-- Change polynomial coordinates by the periods and the branch
constants, retaining the inverse substitution. -/
def affineEquiv (hu : IsUnit U) :
    MvPolynomial (Fin h) ℂ ≃ₐ[ℂ] MvPolynomial (Fin h) ℂ := by
  have hd := (Matrix.isUnit_iff_isUnit_det U).mp hu
  refine AlgEquiv.ofAlgHom (aeval (affine U c)) (aeval (back U⁻¹ c)) ?_ ?_
  · apply algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X]
    exact affine_back U U⁻¹ c (Matrix.nonsing_inv_mul U hd) i
  · apply algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X]
    exact back_affine U U⁻¹ c (Matrix.mul_nonsing_inv U hd) i

theorem affineEquiv_X (hu : IsUnit U) (i : Fin h) :
    affineEquiv c hu (X i) = affine U c i :=
  aeval_X _ i

theorem affineEquiv_symm_X (hu : IsUnit U) (i : Fin h) :
    (affineEquiv c hu).symm (X i) = back U⁻¹ c i :=
  aeval_X _ i

variable (e : Even h) (hu : IsUnit U)
  (hc : ∀ i j, conj (U i j) = U (swapIndices e i) j)

include hc in
/-- The conjugation defect is precisely the difference of the two
branch constants. -/
theorem affine_conjugate (i : Fin h) :
    map (starRingEnd ℂ) (affine U c i) - affine U c (swapIndices e i) =
      C (conj (c i) - c (swapIndices e i)) := by
  simp [affine, Matrix.mulVec, dotProduct, hc]

/-- The affine marking on the relative cohomology for the given
choice of lifts of the absolute generators. -/
def ofMatrix : PeriodMarking e where
  coord := affineEquiv c hu
  degree i := by rw [affineEquiv_X]; exact affine_degree U c i
  conjugate i := by
    rw [affineEquiv_X, affineEquiv_X, affine_conjugate c e hc]
    exact (totalDegree_C _).le

theorem constant_ofMatrix (i : Fin h) :
    constantCoeff ((ofMatrix c e hu hc).coord (X i)) = c i := by
  change constantCoeff (affineEquiv c hu (X i)) = _
  rw [affineEquiv_X]
  simp [affine, Matrix.mulVec, dotProduct]

end
end SectionConjecture.LogBound.JointPlan.Centres.PeriodMarking

import SectionConjecture.LogBound.PlaneAnchor.CollapsedBasis
import SectionConjecture.LogBound.PlaneAnchor.NodalTurn
import Mathlib.Algebra.Exact.Basic

/-!
# The nodal logarithm on rational cohomology

C2 step 5. In the bases from `central_basis` the actual pullback has a
zero block on the waist coordinates. Transfer the rational matrix
calculation to cohomology using these same bases. Integral descent of
the individual columns is independent of the rational rank calculation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Betti Module

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : C(Y, X)) (b : Basis (I ⊕ (J ⊕ I)) ℚ (cohom ℚ Y 1))
    (c : Basis (J ⊕ I) ℚ (cohom ℚ X 1)) (p : I → ℤ)

/-- The descended columns give the matrix of the geometric collapse. -/
theorem collapse_toMatrix (hc : ∀ k, (pull ℚ f).H 1 (c k) = b (.inr k)) :
    LinearMap.toMatrix c b (pullH ℚ f 1) = collapseRows I J := by
  ext (i | k) j <;>
    simp [LinearMap.toMatrix_apply, pullH_apply, hc, collapseRows, Matrix.one_apply,
      Finsupp.single_apply, eq_comm]

/-- The logarithm on the smooth fibre in the marked basis. -/
def nodalLog : Module.End ℚ (cohom ℚ Y 1) :=
  Matrix.toLin b b (logRows J p)

/-- Matrix in the basis fixed by the adapted loops. -/
theorem nodalLog_toMatrix :
    LinearMap.toMatrix b b (nodalLog b p) = logRows J p :=
  LinearMap.toMatrix_toLin b b _

/-- The change carrying the second marking back to the first is one plus
the logarithm. The hypothesis is the conclusion of `shift_of_crossings`. -/
theorem nodalLog_marking (b' : Basis (I ⊕ (J ⊕ I)) ℚ (cohom ℚ Y 1))
    (h : ∀ i, b i = ∑ j, (1 + logRows J p) j i • b' j) :
    (b'.equiv b (Equiv.refl _)).toLinearMap = 1 + nodalLog b p := by
  have hT : 1 + nodalLog b p = Matrix.toLin b b (1 + logRows J p) := by
    simp only [nodalLog, map_add, Matrix.toLin_one, Module.End.one_eq_id]
  rw [hT]
  apply b.ext
  intro i
  rw [Matrix.toLin_self, h i]
  simp

/-- The invariant cycles in rational degree one are precisely the image
of pullback from the nodal fibre. The count is of non-tree edges. -/
theorem nodalLog_spec (hc : ∀ k, (pull ℚ f).H 1 (c k) = b (.inr k)) :
    (nodalLog b p) ^ 2 = 0 ∧
    finrank ℚ (LinearMap.range (nodalLog b p)) = Fintype.card I ∧
    LinearMap.range (pullH ℚ f 1) = LinearMap.ker (nodalLog b p) := by
  obtain ⟨h2, hr, hk⟩ := logRows_spec (J := J) p
  refine ⟨?_, ?_, ?_⟩
  · apply (LinearMap.toMatrix b b).injective
    rw [pow_two, LinearMap.toMatrix_mul, nodalLog_toMatrix, h2, map_zero]
  · exact ((logRows J p).rank_eq_finrank_range_toLin b b).symm.trans hr
  · have he : Function.Exact (collapseRows I J).mulVecLin (logRows J p).mulVecLin ↔
        Function.Exact (pullH ℚ f 1) (nodalLog b p) := by
      refine Function.Exact.iff_of_ladder_linearEquiv
        (e₁ := c.equivFun) (e₂ := b.equivFun) (e₃ := b.equivFun) ?_ ?_
      · rw [← collapse_toMatrix f b c hc]
        apply LinearMap.ext
        intro x
        exact LinearMap.toMatrix_mulVec_repr c b (pullH ℚ f 1) x
      · rw [← nodalLog_toMatrix b p]
        apply LinearMap.ext
        intro y
        exact LinearMap.toMatrix_mulVec_repr b b (nodalLog b p) y
    exact (LinearMap.exact_iff.mp (he.mp (LinearMap.exact_iff.mpr hk.symm))).symm

end SectionConjecture.LogBound.PlaneAnchor.Smoothing

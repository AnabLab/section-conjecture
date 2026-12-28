import SectionConjecture.LogBound.PlaneAnchor.PathLift
import SectionConjecture.LogBound.PlaneAnchor.FaceResidue

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix
open scoped unitInterval Kronecker Matrix.Norms.Elementwise

/-- The rational plane coordinate change can be read off from the two
continuous period expressions before constructing a panel. -/
theorem section_law (n : Type) [DecidableEq n] [Fintype n] : SectionLaw n := by
  intro Q B R hR V hQ
  let F (t : I) := Q t * ((B t).val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ))
  let T (t : I) := (R t).inv ⊗ₖ V.valᵀ
  have hi : Continuous fun t => (R t).inv := by
    change Continuous fun t => ((R t)⁻¹).val
    simpa only [GeneralLinearGroup.coe_inv] using
      Transport.FaceResidue.continuous_inv hR (fun t => (R t).isUnit)
  have ht : Continuous T := by
    apply continuous_matrix
    intro a b
    exact (hi.matrix_elem a.1 b.1).mul continuous_const
  have hf : Continuous fun t => (F t).map (algebraMap ℚ ℂ) := by
    refine (hQ.matrix_mul ht).congr fun t => ?_
    have base : ((B t).val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)).map (algebraMap ℚ ℂ) =
        (B t).val.map (algebraMap ℚ ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext ⟨a, b⟩ ⟨c, d⟩
      by_cases h : b = d <;> simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h]
    dsimp only [F, T]
    rw [Matrix.map_mul, base, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.mul_assoc, (R t).val_inv, Matrix.mul_one, ← Matrix.transpose_mul,
      V.val_inv, Matrix.transpose_one]
  have same : F 1 = F 0 := by
    ext a b
    exact Transport.FaceResidue.eq_of_continuous_ratCast
      (f := fun t => F t a b) (hf.matrix_elem a b) 1 0
  let C := (B 0).inv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)
  calc
    _ = F 1 * C := by
      dsimp only [F, C]
      rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rfl
    _ = F 0 * C := by rw [same]
    _ = Q 0 := by
      dsimp only [F, C]
      rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, (B 0).val_inv,
        Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame

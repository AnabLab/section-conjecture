import SectionConjecture.LogBound.JetHeight.Pivot

/-!
# Right inverses onto the image from a full-rank minor

The argument in §17.3 (`sec:ordinary6`) works for a rectangular
matrix. Use a full-rank compression to define the right inverse
on its image. No full-rank assumption on the input is needed.
-/

namespace SectionConjecture.LogBound.MarkedPivots

noncomputable section

open Matrix
variable {k σ τ : Type} [Field k] [Fintype σ] [Fintype τ] {n : ℕ}

/-- Inverting a compression of full rank gives a right inverse
on the image of the original rectangular matrix. This includes
the zero rank case. -/
theorem on_range (A : Matrix τ σ k) (U : Matrix σ (Fin n) k) (V : Matrix (Fin n) τ k)
    (D : Matrix (Fin n) (Fin n) k) (hd : V * (A * U) = D)
    (hn : D.det ≠ 0) (hr : A.rank ≤ n) :
    A * (U * D⁻¹ * V) * A = A := by
  classical
  have hu : IsUnit D.det := isUnit_iff_ne_zero.mpr hn
  have hfull : D.rank = n := by
    rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr hu), Fintype.card_fin]
  have hrange : LinearMap.range (A * U).mulVecLin = LinearMap.range A.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · change A.rank ≤ (A * U).rank
      refine hr.trans (hfull.symm.le.trans ?_)
      rw [← hd]
      exact rank_mul_le_right V (A * U)
  have hfix : A * (U * D⁻¹ * V) * (A * U) = A * U := by
    rw [Matrix.mul_assoc A, Matrix.mul_assoc (U * D⁻¹), hd,
      Matrix.mul_assoc U, Matrix.nonsing_inv_mul D hu, Matrix.mul_one]
  apply Matrix.ext_of_mulVec_single
  intro j
  let x : σ → k := Pi.single j (1 : k)
  change (A * (U * D⁻¹ * V) * A).mulVecLin x = A.mulVecLin x
  have hx : A.mulVecLin x ∈ LinearMap.range (A * U).mulVecLin := hrange.symm ▸ ⟨x, rfl⟩
  obtain ⟨t, ht⟩ := hx
  rw [mulVecLin_mul (A * _), LinearMap.comp_apply, ← ht,
    ← LinearMap.comp_apply, ← mulVecLin_mul, hfix]

variable [DecidableEq σ] [DecidableEq τ]

/-- Compress using the rows and columns of an actual minor. -/
theorem submatrix_eq (A : Matrix τ σ k) (f : Fin n → τ) (g : Fin n → σ) :
    (1 : Matrix τ τ k).submatrix f id * (A * (1 : Matrix σ σ k).submatrix id g) =
      A.submatrix f g := by
  rw [show A * (1 : Matrix σ σ k).submatrix id g = A.submatrix id g from
    mul_submatrix_one (Equiv.refl σ) g A]
  exact one_submatrix_mul f (Equiv.refl τ) _

end
end SectionConjecture.LogBound.MarkedPivots

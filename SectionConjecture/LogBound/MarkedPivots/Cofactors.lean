import SectionConjecture.LogBound.MarkedPivots.Reading

/-!
# Inverse estimates on a nonzero ordinary minor

Section 17.3 (`sec:ordinary6`). Apply the same cutoff to the
pivot and its cofactors before lifting back to the full matrix.
-/

namespace SectionConjecture.LogBound.MarkedPivots

noncomputable section

open JetHeight
variable {σ τ : Type} {A : Matrix τ σ ℂ} {T : ℝ}

/-- Every adjugate entry is, up to sign, a tested minor of
size one lower. This includes the empty determinant. -/
theorem Small.cofactor (h : Small A T) {n : ℕ} (hn : n ≤ Nat.card τ)
    (f : Fin n → τ) (g : Fin n → σ) (i j : Fin n) :
    ‖(A.submatrix f g).adjugate i j‖ ≤ Real.exp T := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul]
    exact h.above ⟨⟨n, by omega⟩, f ∘ j.succAbove, g ∘ i.succAbove⟩

/-- Entrywise bound for the inverse matrix of a nonzero minor.
The factor two is independent of its size. -/
theorem Small.inv (h : Small A T) (j : Minor τ σ) (hj : determinants A j ≠ 0)
    (a b : Fin j.1.val) :
    ‖(A.submatrix j.2.1 j.2.2)⁻¹ a b‖ ≤ Real.exp (2 * T) := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, norm_mul,
    two_mul, Real.exp_add]
  exact mul_le_mul (h.reciprocal j hj) (h.cofactor (Nat.le_of_lt_succ j.1.isLt) j.2.1 j.2.2 a b)
    (norm_nonneg _) (Real.exp_pos _).le

end
end SectionConjecture.LogBound.MarkedPivots

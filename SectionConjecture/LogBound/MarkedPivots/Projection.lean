import SectionConjecture.LogBound.MarkedPivots.Cofactors
import SectionConjecture.LogBound.MarkedPivots.Restore

/-!
# Extending the inverse to all rows and columns

Section 17.3 (`sec:ordinary6`). Embed the inverse into the full
rectangular matrix. Only the fixed number of rows enters the
constant.
-/

namespace SectionConjecture.LogBound.MarkedPivots

noncomputable section

open JetHeight
variable {σ τ : Type} {A : Matrix τ σ ℂ} {T : ℝ}

private theorem mul_bound {ι : Type} [Fintype ι] {X : Matrix τ ι ℂ} {Y : Matrix ι σ ℂ}
    {U V : ℝ} (hu : 0 ≤ U) (hx : ∀ i j, ‖X i j‖ ≤ U) (hy : ∀ i j, ‖Y i j‖ ≤ V)
    (i : τ) (j : σ) :
    ‖(X * Y) i j‖ ≤ Fintype.card ι * (U * V) := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ _ : ι, U * V := by
      apply norm_sum_le_of_le
      intro a _
      rw [norm_mul]
      exact mul_le_mul (hx i a) (hy a j) (norm_nonneg _) hu
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem unit_bound {ι : Type} [DecidableEq ι] (i j : ι) :
    ‖(1 : Matrix ι ι ℂ) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]
  split <;> simp

/-- Extend the inverse of the selected minor by the row and
column projections. The estimate allows repeated indices and
has no implicit dependence on the entries. -/
theorem Small.extended [DecidableEq σ] [DecidableEq τ] (h : Small A T)
    (p : Pivot A) (i : σ) (j : τ) :
    ‖((1 : Matrix σ σ ℂ).submatrix id p.index.2.2 *
        (A.submatrix p.index.2.1 p.index.2.2)⁻¹ *
        (1 : Matrix τ τ ℂ).submatrix p.index.2.1 id) i j‖ ≤
      (Nat.card τ : ℝ) ^ 2 * Real.exp (2 * T) := by
  let U := (1 : Matrix σ σ ℂ).submatrix id p.index.2.2
  let V := (1 : Matrix τ τ ℂ).submatrix p.index.2.1 id
  have hu : ∀ i j, ‖U i j‖ ≤ 1 := fun i j => unit_bound i _
  have hv : ∀ i j, ‖V i j‖ ≤ 1 := fun i j => unit_bound _ j
  have h₁ := mul_bound zero_le_one hu (h.inv p.index p.nonzero)
  refine (mul_bound (by positivity) h₁ hv i j).trans ?_
  rw [Fintype.card_fin, one_mul, mul_one, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_of_lt_succ p.index.1.isLt)) _)
    (Real.exp_pos _).le

end
end SectionConjecture.LogBound.MarkedPivots

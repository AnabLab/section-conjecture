import SectionConjecture.LogBound.MarkedPivots.Catalog

/-!
# Reading the entries and determinants at the complex embedding

Section 17.3 (`sec:ordinary6`). The list was formed over the
algebraic field. The bounds are needed after the embedding.
-/

namespace SectionConjecture.LogBound.MarkedPivots

noncomputable section

open JetHeight
variable {k σ τ : Type} [Field k] {R : ℕ}
  {z : σ → k} {p : τ → MvPolynomial σ k} {w : k →+* ℂ} {T : ℝ}

/-- The original log test after applying the actual embedding. -/
def Small (A : Matrix τ σ ℂ) (T : ℝ) : Prop :=
  ∀ j, |Real.log ‖joint A j‖| < T

/-- Evaluating the list commutes with forming the whole Taylor
matrix, including all of its minors. -/
theorem small (h : ∀ j, |Real.log ‖w (catalog z p R j)‖| < T) (a : Fin R) :
    Small (matrix (a.val + 1) w (w ∘ z) p) T := by
  let A := matrix (a.val + 1) (algebraMap k k) z p
  have he : A.map w = matrix (a.val + 1) w (w ∘ z) p := by
    exact map_matrix _ w (algebraMap k k) z p
  rw [← he]
  rintro (i | j)
  · exact h ⟨a, .inl i⟩
  · have hj := h ⟨a, .inr j⟩
    change |Real.log ‖w (A.submatrix j.2.1 j.2.2).det‖| < T at hj
    rw [w.map_det] at hj
    exact hj

variable {A : Matrix τ σ ℂ}

/-- The logarithm convention at zero costs nothing for upper
bounds. The lower bound below is only used on nonzero minors. -/
theorem norm_upper {x : ℂ} (h : |Real.log ‖x‖| < T) :
    ‖x‖ ≤ Real.exp T := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, norm_zero]
    exact (Real.exp_pos _).le
  exact ((Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h0)).mp (abs_lt.mp h).2).le

/-- Absolute bound on each matrix entry. -/
theorem Small.entry (h : Small A T) (i : τ) (j : σ) : ‖A i j‖ ≤ Real.exp T :=
  norm_upper (h (.inl (i, j)))

/-- Absolute bound on every minor, including all cofactors
needed in Cramer's rule. -/
theorem Small.above (h : Small A T) (j : Minor τ σ) : ‖determinants A j‖ ≤ Real.exp T :=
  norm_upper (h (.inr j))

/-- A nonzero determinant has a bounded reciprocal. -/
theorem Small.reciprocal (h : Small A T) (j : Minor τ σ) (hj : determinants A j ≠ 0) :
    ‖(determinants A j)⁻¹‖ ≤ Real.exp T := by
  have hl := (Real.lt_log_iff_exp_lt (norm_pos_iff.mpr hj)).mp (abs_lt.mp (h (.inr j))).1
  rw [norm_inv, ← inv_inv (Real.exp T), ← Real.exp_neg]
  exact (inv_le_inv₀ (norm_pos_iff.mpr hj) (Real.exp_pos _)).mpr hl.le

end
end SectionConjecture.LogBound.MarkedPivots

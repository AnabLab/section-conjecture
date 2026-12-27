import SectionConjecture.LogBound.SeedEstimates.NodeFrame
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# An ordered selection of columns adapted to every step of the image flag

For M3 of the Addendum, Proposition `prop:moving`. Choose the columns over
the Laurent field before considering individual points. The same selection
works at all filtration levels, including repeated degrees.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open Matrix

variable {K : Type*} [Field K] {m n : ℕ}

/-- The coordinate of a column in the chosen basis is a ratio of minors. -/
private theorem coordinate_minor (A : Matrix (Fin n) (Fin m) K) (σ : Fin n → Fin m)
    {ι : Type} (τ : ι → Fin m) (i : Fin n) (j : ι) :
    ((A.submatrix id σ)⁻¹ * A.submatrix id τ) i j =
      (A.submatrix id σ).det⁻¹ * (A.submatrix id (Function.update σ i (τ j))).det := by
  let B := A.submatrix id σ
  have he : A.submatrix id (Function.update σ i (τ j)) = B.updateCol i (A.col (τ j)) := by
    ext a b
    by_cases h : b = i
    · subst b
      simp
    · simp [B, h, Function.update_of_ne]
  rw [he, ← cramer_apply, cramer_eq_adjugate_mulVec, inv_def, smul_mul, Matrix.smul_apply,
    Ring.inverse_eq_inv', smul_eq_mul]
  rfl

/-- For a full-row-rank matrix, choose one invertible minor whose columns
of degree at least `p` span the image of that step, simultaneously for all `p`. -/
theorem graded_basis (A : Matrix (Fin n) (Fin m) K) (hA : A.rank = n) (d : Fin m → ℤ) :
    ∃ σ : Fin n → Fin m, (A.submatrix id σ).det ≠ 0 ∧
      ∀ p : ℤ, (A.submatrix id (Subtype.val : StepIx d p → Fin m)).rank ≤
        Fintype.card (StepIx (d ∘ σ) p) := by
  classical
  have hr : A.rank = Fintype.card (Fin n) := by simpa using hA
  let S := Finset.univ.filter fun σ : Fin n → Fin m => (A.submatrix id σ).det ≠ 0
  have hs : S.Nonempty := by
    obtain ⟨τ, hτ⟩ := A.exists_independent_cols hr.ge
    refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    apply (A.det_submatrix_ne_zero_iff hr id τ).mpr
    exact ⟨linearIndependent_iff_card_eq_finrank_span.mpr
      (hr.symm.trans A.rank_eq_finrank_span_row), hτ⟩
  -- Swapping in a column of larger degree must kill the determinant.
  obtain ⟨σ, hσ, hmax⟩ := S.exists_max_image (fun τ => ∑ i, d (τ i)) hs
  have hdet := (Finset.mem_filter.mp hσ).2
  have hswap (i : Fin n) (j : Fin m) (hlt : d (σ i) < d j) :
      (A.submatrix id (Function.update σ i j)).det = 0 := by
    by_contra hn
    apply (hmax (Function.update σ i j)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)).not_gt
    refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ _, by simpa using hlt⟩
    intro k _
    by_cases hk : k = i
    · subst k
      simpa using hlt.le
    · simp [Function.update_of_ne hk]
  refine ⟨σ, hdet, fun p => ?_⟩
  have hi : (A.submatrix id σ)⁻¹.det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hdet
  rw [← rank_mul_eq_right_of_det_ne_zero _ _ hi, Fintype.card_subtype]
  apply rank_le_card_of_support_subset
  rw [Function.support_subset_iff']
  intro i h
  have hlt : d (σ i) < p := by simpa using h
  funext j
  rw [row_apply, coordinate_minor, hswap i j.val (hlt.trans_le j.property), mul_zero]
  rfl

end SectionConjecture.LogBound.SeedEstimates.NodeFrame

import SectionConjecture.LogBound.MarkedPivots.Projection

/-!
# The bound for the inverse on the image

Section 17.3 (`sec:ordinary6`). Cramer's rule at the chosen
minor suffices for both orientations of the rectangular map.
-/

namespace SectionConjecture.LogBound.MarkedPivots

noncomputable section

open JetHeight
variable {σ τ : Type} {A : Matrix τ σ ℂ} {T : ℝ}

/-- A right inverse on the image of a matrix, extended to the
whole target. The specified bound is on its individual entries. -/
def BoundedLift (A : Matrix τ σ ℂ) (M : ℝ) : Prop :=
  ∀ [Fintype σ] [Fintype τ], ∃ B : Matrix σ τ ℂ,
    A * B * A = A ∧ ∀ i j, ‖B i j‖ ≤ M

/-- The transpose uses the same constants. This is the
orientation for the map taking coefficients to linear
combinations of equation rows. -/
theorem BoundedLift.transpose {M : ℝ} (h : BoundedLift A M) :
    BoundedLift A.transpose M := by
  intro _ _
  obtain ⟨B, hb, hB⟩ := h
  refine ⟨B.transpose, ?_, fun i j => hB j i⟩
  rw [Matrix.mul_assoc, ← Matrix.transpose_mul, ← Matrix.transpose_mul, hb]

/-- Every maximal nonzero minor realizes the rank. -/
theorem rank_le [Fintype σ] [Fintype τ] (p : Pivot A) :
    A.rank ≤ p.index.1.val := by
  obtain ⟨f, g, h⟩ := (A.le_rank_iff_minor A.rank).mp le_rfl
  have hh : A.rank < Nat.card τ + 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.lt_succ_of_le A.rank_le_card_height
  exact p.maximal ⟨⟨_, hh⟩, f, g⟩ h

/-- A successful ordinary test supplies a bounded lift at the
chosen pivot, with no factor depending on the scale or the point. -/
theorem Small.lift (h : Small A T) (p : Pivot A) :
    BoundedLift A ((Nat.card τ : ℝ) ^ 2 * Real.exp (2 * T)) := by
  classical
  intro _ _
  exact ⟨_, on_range A _ _ _ (submatrix_eq A p.index.2.1 p.index.2.2)
      p.nonzero (rank_le p), h.extended p⟩

/-- A genuine linear right inverse on the range with the
finite-dimensional sup norm estimate. -/
theorem BoundedLift.linear {M : ℝ} (h : BoundedLift A M) (hM : 0 ≤ M)
    [Fintype σ] [Fintype τ] :
    ∃ L : (τ → ℂ) →ₗ[ℂ] (σ → ℂ),
      (∀ y ∈ LinearMap.range A.mulVecLin, A.mulVecLin (L y) = y) ∧
      ∀ y, ‖L y‖ ≤ (Nat.card τ : ℝ) * M * ‖y‖ := by
  obtain ⟨B, hb, hB⟩ := h
  refine ⟨B.mulVecLin, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    have h₀ := congrArg (fun C : Matrix τ σ ℂ => C.mulVecLin x) hb
    simpa only [Matrix.mulVecLin_mul, LinearMap.comp_apply] using h₀
  · intro y
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change ‖∑ j, B i j * y j‖ ≤ _
    calc
      _ ≤ ∑ _ : τ, M * ‖y‖ := by
        apply norm_sum_le_of_le
        intro j _
        rw [norm_mul]
        exact mul_le_mul (hB i j) (norm_le_pi_norm y j) (norm_nonneg _) hM
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, mul_assoc]

end
end SectionConjecture.LogBound.MarkedPivots

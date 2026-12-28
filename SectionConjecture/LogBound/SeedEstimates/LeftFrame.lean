import SectionConjecture.LogBound.SeedEstimates.FamilyFrames
import SectionConjecture.LogBound.SeedEstimates.NodeFrame

/-!
# Constant changes of frame on the moving disc

Addendum, Proposition "The moving system" (M3). Passing to horizontal
coordinates uses one matrix for each marked centre. Its entries and
inverse entries are bounded uniformly on the window, and its derivative
in the disc variable vanishes.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open NodeFrame

/-- A change of coordinates constant on each disc leaves the logarithmic
derivative unchanged. Uniform bounds on the change and its inverse suffice
to keep the original disc, with no continuity assumption in the parameter. -/
theorem FrameFamilyBounds.left_mul {α : Type} {m : ℕ} {W : Set α} {d : Fin m → ℤ}
    {Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ} {r C K : ℝ}
    (h : FrameFamilyBounds W d Φ r C) (A : α → Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ y ∈ W, IsUnit (A y))
    (hc : ∀ y ∈ W, ∀ i j, ‖A y i j‖ ≤ K)
    (hi : ∀ y ∈ W, ∀ i j, ‖(A y)⁻¹ i j‖ ≤ K) :
    ∃ L : ℝ, 0 < L ∧ FrameFamilyBounds W d (fun y s => A y * Φ y s) r L := by
  let L := max 1 (max C ((m : ℝ) * (K * C)))
  have hC : C ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hKC : (m : ℝ) * (K * C) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro y hy s hs
  obtain ⟨hd, hu, hb, hib, hω, hgr, hlip⟩ := h y hy s hs
  have hder : entryDeriv (fun t => A y * Φ y t) s = A y * entryDeriv (Φ y) s := by
    ext i j
    simp only [entryDeriv, Matrix.of_apply, Matrix.mul_apply]
    exact HasDerivAt.deriv (HasDerivAt.fun_sum fun k _ =>
      (hd k j).hasDerivAt.const_mul (A y i k))
  have hlog : (A y * Φ y s)⁻¹ * entryDeriv (fun t => A y * Φ y t) s =
      (Φ y s)⁻¹ * entryDeriv (Φ y) s := by
    rw [hder, Matrix.mul_inv_rev, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA y hy))]
  refine ⟨differentiableAt_mul_entry _ hd, (hA y hy).mul hu, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact (norm_mul_apply_le _ _ (hc y hy) hb i j).trans (by simpa using hKC)
  · intro i j
    rw [Matrix.mul_inv_rev]
    refine (norm_mul_apply_le _ _ hib (hi y hy) i j).trans ?_
    rw [Fintype.card_fin, mul_comm C K]
    exact hKC
  · intro i j
    rw [hlog]
    exact (hω i j).trans hC
  · intro i j hij
    rw [hlog]
    exact hgr i j hij
  · intro i j
    rw [← Matrix.sub_apply, ← Matrix.mul_sub]
    have hdiff : ∀ i j, ‖(Φ y s - Φ y 0) i j‖ ≤ C * ‖s‖ := hlip
    refine (norm_mul_apply_le _ _ (hc y hy) hdiff i j).trans ?_
    rw [Fintype.card_fin, ← mul_assoc K C, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hKC (norm_nonneg _)

end SectionConjecture.LogBound.SeedEstimates

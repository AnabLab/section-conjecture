import SectionConjecture.LogBound.SeedEstimates.FamilyFrames
import SectionConjecture.LogBound.SeedEstimates.NodeFrame

/-!
# Uniform analytic bounds for paired frames

For M3 of the Addendum, Proposition `prop:moving`. The two input frames are
evaluated at the same mark and disk coordinate. A prescribed ordering of
their tensor basis serves for every mark, including the centre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open Matrix
open scoped Kronecker

variable {α : Type} {k m n : ℕ} {W : Set α} {d : Fin m → ℤ} {e : Fin n → ℤ}
  {Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ} {Ψ : α → ℂ → Matrix (Fin n) (Fin n) ℂ}
  {r C D : ℝ}

private theorem product_diff {a b a₀ b₀ s : ℂ}
    (ha : ‖a‖ ≤ C) (hb : ‖b₀‖ ≤ D)
    (hla : ‖a - a₀‖ ≤ C * ‖s‖) (hlb : ‖b - b₀‖ ≤ D * ‖s‖) :
    ‖a * b - a₀ * b₀‖ ≤ (C * D + C * D) * ‖s‖ := by
  have hC := (norm_nonneg a).trans ha
  rw [show a * b - a₀ * b₀ = a * (b - b₀) + (a - a₀) * b₀ by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ C * (D * ‖s‖) + (C * ‖s‖) * D :=
      add_le_add (mul_le_mul ha hlb (norm_nonneg _) hC)
        (mul_le_mul hla hb (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))
    _ = _ := by ring

/-- The tensor product of two uniformly transverse frames has degrees
given by addition in the prescribed tensor basis. -/
theorem FrameFamilyBounds.tensor (hΦ : FrameFamilyBounds W d Φ r C)
    (hΨ : FrameFamilyBounds W e Ψ r D) (t : Fin k ≃ Fin m × Fin n) :
    ∃ L : ℝ, 0 < L ∧ FrameFamilyBounds W (fun j => d (t j).1 + e (t j).2)
      (fun y s => (Φ y s ⊗ₖ Ψ y s).submatrix t t) r L := by
  let L := max 1 (max (C + D) (C * D + C * D))
  have hsum : C + D ≤ L := le_max_of_le_right (le_max_left _ _)
  have hprod : C * D + C * D ≤ L := le_max_of_le_right (le_max_right _ _)
  have mul_bound {a b : ℂ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ D) : ‖a * b‖ ≤ L := by
    have hc := (norm_nonneg a).trans ha
    have hcd := mul_nonneg hc ((norm_nonneg b).trans hb)
    rw [norm_mul]
    exact (mul_le_mul ha hb (norm_nonneg _) hc).trans
      ((le_add_of_nonneg_right hcd).trans hprod)
  refine ⟨L, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro y hy s hs
  obtain ⟨df, uf, bf, ibf, dbf, lowf, lipf⟩ := hΦ y hy s hs
  obtain ⟨dg, ug, bg, ibg, dbg, lowg, lipg⟩ := hΨ y hy s hs
  have hf := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp uf)
  have hg := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ug)
  have hinv : ((Φ y s)⁻¹ ⊗ₖ (Ψ y s)⁻¹).submatrix t t *
      (Φ y s ⊗ₖ Ψ y s).submatrix t t = 1 := by
    rw [submatrix_mul_equiv, ← mul_kronecker_mul, hf, hg, one_kronecker_one, submatrix_one_equiv]
  have hder : entryDeriv (fun z => (Φ y z ⊗ₖ Ψ y z).submatrix t t) s =
      (entryDeriv (Φ y) s ⊗ₖ Ψ y s + Φ y s ⊗ₖ entryDeriv (Ψ y) s).submatrix t t := by
    ext i j
    exact ((df (t i).1 (t j).1).hasDerivAt.mul (dg (t i).2 (t j).2).hasDerivAt).deriv
  have hlog : ((Φ y s ⊗ₖ Ψ y s).submatrix t t)⁻¹ *
      entryDeriv (fun z => (Φ y z ⊗ₖ Ψ y z).submatrix t t) s =
      (((Φ y s)⁻¹ * entryDeriv (Φ y) s) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) +
        (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ ((Ψ y s)⁻¹ * entryDeriv (Ψ y) s)).submatrix t t := by
    rw [inv_eq_left_inv hinv, hder, submatrix_mul_equiv, Matrix.mul_add,
      ← mul_kronecker_mul, ← mul_kronecker_mul, hf, hg]
  refine ⟨fun i j => (df (t i).1 (t j).1).mul (dg (t i).2 (t j).2),
    (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse hinv),
    fun i j => mul_bound (bf _ _) (bg _ _), ?_, ?_, ?_, ?_⟩
  · rw [inv_eq_left_inv hinv]
    exact fun i j => mul_bound (ibf _ _) (ibg _ _)
  · intro i j
    rw [hlog, submatrix_apply, Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply]
    have hone {l : ℕ} (a b : Fin l) : ‖(1 : Matrix (Fin l) (Fin l) ℂ) a b‖ ≤ 1 := by
      rw [Matrix.one_apply]
      split <;> simp
    refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans hsum)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hone _ _)).trans (dbf _ _)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hone _ _)).trans (dbg _ _)
  · intro i j hij
    rw [hlog, submatrix_apply, Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply,
      Matrix.one_apply, Matrix.one_apply]
    dsimp only at hij
    refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : ℂ))
    · split
      · next heq =>
          rw [heq] at hij
          rw [lowf (t i).1 (t j).1 (by omega), zero_mul]
      · exact mul_zero _
    · split
      · next heq =>
          rw [heq] at hij
          rw [lowg (t i).2 (t j).2 (by omega), mul_zero]
      · exact zero_mul _
  · intro i j
    have h0 : ‖(0 : ℂ)‖ < r := by simpa using lt_of_le_of_lt (norm_nonneg _) hs
    have bg₀ := (hΨ y hy 0 h0).2.2.1
    exact (product_diff (bf (t i).1 (t j).1) (bg₀ (t i).2 (t j).2)
      (lipf _ _) (lipg _ _)).trans (mul_le_mul_of_nonneg_right hprod (norm_nonneg _))

end SectionConjecture.LogBound.SeedEstimates

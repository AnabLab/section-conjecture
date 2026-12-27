import SectionConjecture.LogBound.SeedEstimates.FamilyFrames
import SectionConjecture.LogBound.SeedEstimates.GradedChoice

/-!
# Ordered sums of two marked frames

The two summands use the same centre and disk variable. A single
choice of order works for the degrees, the analytic frame and the
formal matrix at every mark.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open Matrix

variable {α : Type} {k m n : ℕ} {W : Set α} {d : Fin m → ℤ} {e : Fin n → ℤ}
    {Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ} {Ψ : α → ℂ → Matrix (Fin n) (Fin n) ℂ}
    {r C D : ℝ}

private theorem sum_left_inv {R : Type} [CommRing R]
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (hA : IsUnit A) (hB : IsUnit B) (t : Fin k ≃ Fin m ⊕ Fin n) :
    (fromBlocks A⁻¹ 0 0 B⁻¹).submatrix t t * (fromBlocks A 0 0 B).submatrix t t = 1 := by
  have ha := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hA)
  have hb := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hB)
  rw [submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ha, hb, fromBlocks_one,
    submatrix_one_equiv]

/-- The ordered sum of two invertible frames is invertible over the same ring. -/
theorem NodeFrame.sumMatrix_unit {R : Type} [CommRing R]
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (t : Fin k ≃ Fin m ⊕ Fin n) (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit ((fromBlocks A 0 0 B).submatrix t t) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse (sum_left_inv hA hB t))

private theorem sum_bound {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    {L : ℝ} (hl : 0 ≤ L) (ha : ∀ i j, ‖A i j‖ ≤ L) (hb : ∀ i j, ‖B i j‖ ≤ L) :
    ∀ i j, ‖fromBlocks A 0 0 B i j‖ ≤ L := by
  rintro (i | i) (j | j)
  · exact ha i j
  · simpa using hl
  · simpa using hl
  · exact hb i j

/-- The ordered direct sum preserves uniform frame bounds and transversality. -/
theorem FrameFamilyBounds.sum (hΦ : FrameFamilyBounds W d Φ r C)
    (hΨ : FrameFamilyBounds W e Ψ r D) (t : Fin k ≃ Fin m ⊕ Fin n) :
    ∃ L : ℝ, 0 < L ∧ FrameFamilyBounds W (fun j => Sum.elim d e (t j))
      (fun y s => (fromBlocks (Φ y s) 0 0 (Ψ y s)).submatrix t t) r L := by
  let L := max 1 (max C D)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC : C ≤ L := le_max_of_le_right (le_max_left _ _)
  have hD : D ≤ L := le_max_of_le_right (le_max_right _ _)
  refine ⟨L, hL, ?_⟩
  intro y hy s hs
  obtain ⟨df, uf, bf, ibf, dbf, lowf, lipf⟩ := hΦ y hy s hs
  obtain ⟨dg, ug, bg, ibg, dbg, lowg, lipg⟩ := hΨ y hy s hs
  have hder : entryDeriv (fun z => (fromBlocks (Φ y z) 0 0 (Ψ y z)).submatrix t t) s =
      (fromBlocks (entryDeriv (Φ y) s) 0 0 (entryDeriv (Ψ y) s)).submatrix t t := by
    ext i j
    simp only [entryDeriv, of_apply, submatrix_apply]
    cases t i <;> cases t j <;> simp
  have hinv := inv_eq_left_inv (sum_left_inv uf ug t)
  have hlog : ((fromBlocks (Φ y s) 0 0 (Ψ y s)).submatrix t t)⁻¹ *
      entryDeriv (fun z => (fromBlocks (Φ y z) 0 0 (Ψ y z)).submatrix t t) s =
      (fromBlocks ((Φ y s)⁻¹ * entryDeriv (Φ y) s) 0 0
        ((Ψ y s)⁻¹ * entryDeriv (Ψ y) s)).submatrix t t := by
    rw [hinv, hder, submatrix_mul_equiv, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  refine ⟨?_, NodeFrame.sumMatrix_unit t uf ug, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [submatrix_apply]
    cases t i <;> cases t j
    · exact df _ _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact dg _ _
  · exact fun i j => sum_bound hL.le (fun a b => (bf a b).trans hC)
      (fun a b => (bg a b).trans hD) (t i) (t j)
  · rw [hinv]
    exact fun i j => sum_bound hL.le (fun a b => (ibf a b).trans hC)
      (fun a b => (ibg a b).trans hD) (t i) (t j)
  · intro i j
    rw [hlog]
    exact sum_bound hL.le (fun a b => (dbf a b).trans hC)
      (fun a b => (dbg a b).trans hD) (t i) (t j)
  · intro i j
    rw [hlog, submatrix_apply]
    dsimp only
    cases t i <;> cases t j
    · exact lowf _ _
    · exact fun _ => rfl
    · exact fun _ => rfl
    · exact lowg _ _
  · intro i j
    simp only [submatrix_apply]
    cases t i <;> cases t j
    · exact (lipf _ _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
    · simpa using mul_nonneg hL.le (norm_nonneg s)
    · simpa using mul_nonneg hL.le (norm_nonneg s)
    · exact (lipg _ _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))

namespace NodeFrame

open OAI.NumberTheory.Transcendence
open scoped PowerSeries

variable {R : Type} [CommRing R] {φ : α → R →+* ℂ}
    {A : Matrix (Fin m) (Fin m) R⟦X⟧} {B : Matrix (Fin n) (Fin n) R⟦X⟧}

/-- Reading the Taylor matrix of the ordered sum uses the original
specialization for both summands. -/
theorem HasSeriesFrame.sum (hs : HasSeriesFrame W φ A Φ) (ht : HasSeriesFrame W φ B Ψ)
    (t : Fin k ≃ Fin m ⊕ Fin n) :
    HasSeriesFrame W φ ((fromBlocks A 0 0 B).submatrix t t)
      (fun y s => (fromBlocks (Φ y s) 0 0 (Ψ y s)).submatrix t t) := by
  intro y hy i j
  simp only [submatrix_apply]
  cases t i <;> cases t j
  · exact hs y hy _ _
  · exact (taylorSeries_zero 0).trans (map_zero (PowerSeries.map (φ y))).symm
  · exact (taylorSeries_zero 0).trans (map_zero (PowerSeries.map (φ y))).symm
  · exact ht y hy _ _

/-- The two summands may have different radii. Retain their intersection
with the same basis order at every mark. -/
theorem sum_series (hs : HasSeriesFrame W φ A Φ) (ht : HasSeriesFrame W φ B Ψ)
    (hA : IsUnit A) (hB : IsUnit B) {r' : ℝ}
    (hΦ : FrameFamilyBounds W d Φ r C) (hΨ : FrameFamilyBounds W e Ψ r' D)
    (t : Fin k ≃ Fin m ⊕ Fin n) :
    IsUnit ((fromBlocks A 0 0 B).submatrix t t) ∧
    HasSeriesFrame W φ ((fromBlocks A 0 0 B).submatrix t t)
      (fun y s => (fromBlocks (Φ y s) 0 0 (Ψ y s)).submatrix t t) ∧
    ∃ L : ℝ, 0 < L ∧ FrameFamilyBounds W (fun j => Sum.elim d e (t j))
      (fun y s => (fromBlocks (Φ y s) 0 0 (Ψ y s)).submatrix t t) (min r r') L := by
  have h₁ : FrameFamilyBounds W d Φ (min r r') C :=
    fun _ hy _ hz => hΦ _ hy _ (lt_of_lt_of_le hz (min_le_left _ _))
  have h₂ : FrameFamilyBounds W e Ψ (min r r') D :=
    fun _ hy _ hz => hΨ _ hy _ (lt_of_lt_of_le hz (min_le_right _ _))
  exact ⟨sumMatrix_unit t hA hB, hs.sum ht t, h₁.sum h₂ t⟩

end NodeFrame

end SectionConjecture.LogBound.SeedEstimates

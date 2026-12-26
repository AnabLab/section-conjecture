import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Invertibility of the limiting period matrix

Order the cycles and the forms independently. The diagonal blocks pair waist
cycles with residue flows, component cycles with component forms, and graph
cycles with jumps. No control of the entries below the diagonal is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Matrix

variable {I J K n : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype n] [DecidableEq n]

private theorem isUnit_of_upper_right_zero (A : Matrix (I ⊕ J) (I ⊕ J) ℂ)
    (hz : A.toBlocks₁₂ = 0) (hl : IsUnit A.toBlocks₁₁) (hr : IsUnit A.toBlocks₂₂) :
    IsUnit A := by
  rw [isUnit_iff_isUnit_det, ← fromBlocks_toBlocks A, hz, det_fromBlocks_zero₁₂]
  exact (A.toBlocks₁₁.isUnit_iff_isUnit_det.mp hl).mul
    (A.toBlocks₂₂.isUnit_iff_isUnit_det.mp hr)

/-- The three diagonal pairings suffice for invertibility in the original coordinates. -/
theorem isUnit_limiting_period (M : Matrix n n ℂ) (e e' : n ≃ I ⊕ (J ⊕ K))
    (hIJ : ∀ i j, M (e.symm (.inl i)) (e'.symm (.inr (.inl j))) = 0)
    (hIK : ∀ i k, M (e.symm (.inl i)) (e'.symm (.inr (.inr k))) = 0)
    (hJK : ∀ j k, M (e.symm (.inr (.inl j))) (e'.symm (.inr (.inr k))) = 0)
    (hI : IsUnit (reindex e e' M).toBlocks₁₁)
    (hJ : IsUnit (reindex e e' M).toBlocks₂₂.toBlocks₁₁)
    (hK : IsUnit (reindex e e' M).toBlocks₂₂.toBlocks₂₂) :
    IsUnit M := by
  apply (isUnit_submatrix_equiv e.symm e'.symm).mp
  refine isUnit_of_upper_right_zero (reindex e e' M) ?_ hI ?_
  · apply Matrix.ext
    rintro i (j | k)
    · exact hIJ i j
    · exact hIK i k
  · exact isUnit_of_upper_right_zero _ (Matrix.ext hJK) hJ hK

/-- A rational perfect pairing stays invertible after the waist integral contributes 2πi. -/
theorem isUnit_waist_pairing {D : Matrix I I ℚ} (hD : IsUnit D) :
    IsUnit ((2 * Real.pi * Complex.I) • D.map (algebraMap ℚ ℂ)) := by
  have h : IsUnit (2 * Real.pi * Complex.I) := isUnit_iff_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
  rw [Algebra.smul_def]
  exact (h.map (algebraMap ℂ (Matrix I I ℂ))).mul (hD.map (algebraMap ℚ ℂ).mapMatrix)


/-- Diagonal data at one reference point of the face, with the cycles
and forms indexed independently. The first pairing is rational before
integration. The last pairing uses jumps after the line correction. -/
structure FaceBlocks (M : Matrix n n ℂ) (e e' : n ≃ I ⊕ (J ⊕ K)) where
  residue : Matrix I I ℚ
  perfect : IsUnit residue
  waist : (reindex e e' M).toBlocks₁₁ =
    (2 * Real.pi * Complex.I) • residue.map (algebraMap ℚ ℂ)
  component : IsUnit (reindex e e' M).toBlocks₂₂.toBlocks₁₁
  jump : IsUnit (reindex e e' M).toBlocks₂₂.toBlocks₂₂
  zero_residue : ∀ i j, M (e.symm (.inl i)) (e'.symm (.inr j)) = 0
  exact_on_components : ∀ j k, M (e.symm (.inr (.inl j))) (e'.symm (.inr (.inr k))) = 0

/-- The three diagonal pairings give a unit in the original marking. -/
theorem FaceBlocks.unit {M : Matrix n n ℂ} {e e' : n ≃ I ⊕ (J ⊕ K)}
    (b : FaceBlocks M e e') : IsUnit M :=
  isUnit_limiting_period M e e' (fun i j => b.zero_residue i (.inl j))
    (fun i k => b.zero_residue i (.inr k)) b.exact_on_components
    (b.waist.symm ▸ isUnit_waist_pairing b.perfect) b.component b.jump

end SectionConjecture.LogBound.PlaneAnchor

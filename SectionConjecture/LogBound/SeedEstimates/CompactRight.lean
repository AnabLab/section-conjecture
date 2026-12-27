import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# Uniform one-sided inverses on compact sets

The Gram formula uses the same columns throughout the window. It
requires no choice of a pivot minor common to the whole window.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {α i j : Type} [TopologicalSpace α] [Fintype i] [Fintype j]

/-- Choose a right inverse with a uniform bound on all its entries. -/
theorem compact_right [DecidableEq j]
    (W : Set α) (hW : IsCompact W) (A : α → Matrix j i ℂ) (hA : ContinuousOn A W)
    (right : ∀ p ∈ W, ∃ R : Matrix i j ℂ, A p * R = 1) :
    ∃ R : α → Matrix i j ℂ, (∀ p ∈ W, A p * R p = 1) ∧
      ∃ C : ℝ, ∀ p ∈ W, ∀ a b, ‖R p a b‖ ≤ C := by
  let G (p : α) := A p * (A p)ᴴ
  have unit (p : α) (hp : p ∈ W) : IsUnit (G p).det := by
    obtain ⟨T, hT⟩ := right p hp
    have inj : Function.Injective (A p).vecMul := by
      intro x y e
      simpa only [vecMul_vecMul, hT, vecMul_one] using congrArg (fun u => u ᵥ* T) e
    exact (isUnit_iff_isUnit_det _).mp (PosDef.mul_conjTranspose_self (A p) inj).isUnit
  let R (p : α) := (A p)ᴴ * (G p)⁻¹
  refine ⟨R, ?_, ?_⟩
  · intro p hp
    unfold R
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv (G p) (unit p hp)
  · have h : Continuous (fun p : W => A p) := hA.domRestrict
    have hg : Continuous (fun p : W => G p) := h.matrix_mul h.matrix_conjTranspose
    have hi : Continuous (fun p : W => (G p)⁻¹) := by
      refine continuous_iff_continuousAt.mpr fun p => ?_
      have hc := continuousAt_matrix_inv (G p) (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (unit p p.property).ne_zero)
      exact hc.comp (f := fun q : W => G q) (x := p) hg.continuousAt
    have hr : ContinuousOn R W :=
      continuousOn_iff_continuous_domRestrict.mpr (h.matrix_conjTranspose.matrix_mul hi)
    obtain ⟨C, hC⟩ := hW.exists_bound_of_continuousOn hr
    exact ⟨C, fun p hp a b =>
      (norm_entry_le_entrywise_sup_norm (R p) (i := a) (j := b)).trans (hC p hp)⟩

/-- The transpose argument gives the corresponding bound on left inverses. -/
theorem compact_left [DecidableEq i]
    (W : Set α) (hW : IsCompact W) (A : α → Matrix j i ℂ) (hA : ContinuousOn A W)
    (left : ∀ p ∈ W, ∃ L : Matrix i j ℂ, L * A p = 1) :
    ∃ L : α → Matrix i j ℂ, (∀ p ∈ W, L p * A p = 1) ∧
      ∃ C : ℝ, ∀ p ∈ W, ∀ a b, ‖L p a b‖ ≤ C := by
  have ht : ContinuousOn (fun p => (A p)ᵀ) W :=
    continuousOn_iff_continuous_domRestrict.mpr hA.domRestrict.matrix_transpose
  have right (p : α) (hp : p ∈ W) : ∃ T : Matrix j i ℂ, (A p)ᵀ * T = 1 := by
    obtain ⟨L, e⟩ := left p hp
    exact ⟨Lᵀ, by simpa only [transpose_mul, transpose_one] using congrArg Matrix.transpose e⟩
  obtain ⟨R, hr, C, hC⟩ := compact_right W hW _ ht right
  refine ⟨fun p => (R p)ᵀ, ?_, C, fun p hp a b => hC p hp b a⟩
  intro p hp
  simpa only [transpose_mul, transpose_transpose, transpose_one] using
    congrArg Matrix.transpose (hr p hp)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

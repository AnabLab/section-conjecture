import SectionConjecture.LogBound.SeedEstimates.LeftFrame
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Periods in the numbered output basis

The period matrix is fixed along the disk of each marked centre. The
chosen numbering of the ordinary output frame works at every point,
including zero.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open Matrix
open OAI.NumberTheory.Transcendence MatrixApprox PeriodBounds
open FlagInterpolation (push push_mul std)

/-- Restore the marked periods in the output frame without changing
the radius or the degree order. -/
theorem period_change {P I : Type} [Fintype I] [DecidableEq I] {W : Set P} {m : ℕ}
    (e : Fin m ≃ I) {d : Fin m → ℤ} {Φ : P → ℂ → Matrix (Fin m) (Fin m) ℂ} {r C : ℝ}
    (h : FrameFamilyBounds W d Φ r C) (A : P → GL I ℂ)
    (hb : ∃ L : ℝ, ∀ p ∈ W, ∀ i j, ‖(A p).val i j‖ ≤ L ∧ ‖(A p)⁻¹.val i j‖ ≤ L) :
    ∃ L : ℝ, ∃ Ψ : P → ℂ → Matrix (Fin m) (Fin m) ℂ, 0 < L ∧
      FrameFamilyBounds W d Ψ r L ∧
      ∀ p z, push (A p).val (push (basisMap ℂ e) (push (Φ p z) (std d))) =
        push (basisMap ℂ e) (push (Ψ p z) (std d)) := by
  obtain ⟨K, hK⟩ := hb
  obtain ⟨L, hL, bounds⟩ := h.left_mul (K := K) (fun p => (A p).val.submatrix e e)
    (fun p _ => (isUnit_submatrix_equiv _ _).mpr (A p).isUnit)
    (fun p hp i j => (hK p hp (e i) (e j)).1)
    (by
      intro p hp i j
      rw [inv_submatrix_equiv, ← coe_units_inv]
      exact (hK p hp (e i) (e j)).2)
  refine ⟨L, _, hL, bounds, ?_⟩
  intro p z
  have he : (A p).val * basisMap ℂ e = basisMap ℂ e * (A p).val.submatrix e e := by
    rw [mul_basisMap, basisMap_mul]
    ext i j
    simp
  rw [← push_mul, he, push_mul, ← push_mul _ (Φ p z)]

end SectionConjecture.LogBound.SeedEstimates.NodeFrame

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span

/-!
# Residue correction preserving the time-zero face

This file proves the adjugate correction in C2.3 of the curve construction on issue #2721,
as specified in issue #3108. One operator kills all residues and preserves the prescribed
time-zero values of vectors whose residues vanish there.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open Matrix

variable {A I J : Type} [CommRing A] [Fintype I] [DecidableEq I] [Fintype J]

/-- Drop one pole coordinate using total residue zero. M is the matrix
of the remaining residues. N is a lift of a right inverse on w = 0. -/
theorem correct (w : A) (M : Matrix I J A) (N : Matrix J I A)
    (face : ∀ i k, w ∣ (M * N - 1 : Matrix I I A) i k) :
    ∃ f : A, w ∣ f - 1 ∧ ∃ T : Matrix J J A,
      M * T = 0 ∧ (∀ x : J → A, M *ᵥ x = 0 → T *ᵥ x = f • x) ∧
      ∀ x : J → A, (∀ i, w ∣ (M *ᵥ x) i) → ∀ j, w ∣ (T *ᵥ x - x) j := by
  classical
  let K : Ideal A := Ideal.span {w}
  let q : A →+* A ⧸ K := Ideal.Quotient.mk K
  have hq (a : A) : q a = 0 ↔ w ∣ a := by
    exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hface : q.mapMatrix (M * N) = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one q.mapMatrix, ← map_sub]
    ext i k
    exact (hq _).2 (face i k)
  have hdet : q (M * N).det = 1 := by
    rw [q.map_det, hface, det_one]
  refine ⟨(M * N).det, (hq _).1 ?_,
    (M * N).det • 1 - N * adjugate (M * N) * M, ?_, ?_, ?_⟩
  · rw [map_sub, hdet, map_one, sub_self]
  · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      ← Matrix.mul_assoc M, ← Matrix.mul_assoc M, mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, sub_self]
  · intro x hx
    simp only [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, hx,
      mulVec_zero, sub_zero]
  · intro x hx j
    have hMx : q ∘ (M *ᵥ x) = 0 := by
      funext i
      exact (hq _).2 (hx i)
    apply (hq _).1
    rw [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, hdet,
      one_mul, q.map_mulVec, hMx, mulVec_zero, Pi.zero_apply, sub_zero, sub_self]

end SectionConjecture.LogBound.PlaneAnchor.Adjoint

import SectionConjecture.LogBound.PlaneAnchor.LimitComparison
import SectionConjecture.LogBound.PlaneAnchor.LimitHodge

/-!
# The Hodge flag in the actual limiting comparison

The normalized invariant column has de Rham inverse image c • (-b, 1).
Only the second entry is needed to calculate the Hodge flag of the quotient.
The shear need not be rational. It induces the identity on the weight grades.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitComparison

open Matrix LimitFrame LimitColumns LimitHodge
open scoped Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.FlagInterpolation

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Calculate the projected period, including the off-diagonal contribution
of the second Legendre period. -/
theorem projected (A U : Matrix n n ℂ) (V : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (j k : Fin 2 → ℂ) (a b : ℂ) {c : ℂ} (hc : c ≠ 0)
    (hj : V.val *ᵥ (c • ![-b, 1]) = j) :
    projection A j k a * (U ⊗ₖ V.invᵀ) * put ℂ n 1 =
      c • ((1 + (c⁻¹ * (a⁻¹ * (V.inv *ᵥ k) 1)) • A) * U) := by
  have e : V.inv *ᵥ j = c • ![-b,1] := by
    rw [← hj, mulVec_mulVec, V.inv_val, one_mulVec]
  have eq (u : Fin 2 → ℂ) : onLine u * (U ⊗ₖ V.invᵀ) * put ℂ n 1 =
        (V.inv *ᵥ u) 1 • U := by
    rw [onLine_kronecker, transpose_transpose, Matrix.mul_assoc U, read_put,
      Matrix.mul_smul, Matrix.mul_one]
  rw [projection, Matrix.add_mul, Matrix.add_mul, eq,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc A, Matrix.mul_assoc A, eq,
    Matrix.mul_smul, e, Matrix.add_mul, Matrix.one_mul, smul_add, Matrix.smul_mul]
  simp [smul_smul, hc]

omit [DecidableEq n] in
private theorem push_scale (S : Matrix n n ℂ) (F : Tape ℂ n) {c : ℂ} (hc : c ≠ 0) :
    push (c • S) F = push S F := by
  funext p
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨c • x, (F p).smul_mem _ hx, by rw [mulVecLin_apply, mulVecLin_apply,
      mulVec_smul, smul_mulVec]⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨c⁻¹ • x, (F p).smul_mem _ hx, by rw [mulVecLin_apply, mulVecLin_apply,
      smul_mulVec, mulVec_smul, smul_inv_smul₀ hc]⟩

/-- The limit MHS of the plane system determines a quotient MHS in the
same vector space. The flag is exactly the one given by the projected
period, and its restriction to the central subspace is unchanged. -/
theorem quotient_flag (M : MHS n) (A U : Matrix n n ℂ)
    (V : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (j k : Fin 2 → ℂ) (a b : ℂ) {c : ℂ} (hc : c ≠ 0)
    (hj : V.val *ᵥ (c • ![-b, 1]) = j)
    (sq : A.mulVecLin ^ 2 = 0)
    (lower : ∀ i, (M.W i).map A.mulVecLin ≤ M.W (i - 1))
    (d : n → ℤ) (hf : M.F = push U (std d)) :
    ∃ Y : MHS n, Y.W = M.W ∧
      Y.F = push (projection A j k a * (U ⊗ₖ V.invᵀ) * put ℂ n 1) (std d) ∧
      ∀ p, (Y.F p).comap (LinearMap.ker A.mulVecLin).subtype =
        (M.F p).comap (LinearMap.ker A.mulVecLin).subtype := by
  let s := c⁻¹ * (a⁻¹ * (V.inv *ᵥ k) 1)
  refine ⟨shear M sq lower s, rfl, ?_, shear_F_ker M sq lower s⟩
  rw [projected A U V j k a b hc hj, push_scale _ _ hc, push_mul, ← hf]
  funext p
  rw [shear_F]
  change (M.F p).map _ = (M.F p).map (1 + s • A).mulVecLin
  congr 1
  ext x
  simp

end SectionConjecture.LogBound.PlaneAnchor.LimitComparison

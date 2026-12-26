import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The leading determinant of a transverse first jet

This proves the finite-dimensional determinant calculation of issue #3026, used in C2 steps 1
and 5 of the plan on issue #2721. A basis adapted to the kernel extracts precisely one factor
of `X` per kernel vector. Transversality makes the remaining constant determinant nonzero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor
open Matrix Polynomial

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace LeadingDet

/-- A square matrix with trivial kernel has nonzero determinant. -/
private theorem det_ne_zero (M : Matrix I I K)
    (h : ∀ x, M *ᵥ x = 0 → x = 0) : M.det ≠ 0 := by
  intro hz
  obtain ⟨x, hx, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  exact hx (h x hMx)

/-- Extract the kernel-column factors and normalize by the constant change of basis. -/
private theorem factor (A B U : Matrix I I K) (s : I → Bool) (v : ℕ)
    (hU : U.det ≠ 0)
    (hA : ∀ j, s j = true → ∀ i, (A * U) i j = 0)
    (hD : (Matrix.of fun i j ↦ if s j then (B * U) i j else (A * U) i j).det ≠ 0)
    (hv : (∏ j, if s j then (X : Polynomial K) else 1) = X ^ v) :
    ∃ u : K, u ≠ 0 ∧ ∀ H : Matrix I I (Polynomial K),
      ∃ Q : Polynomial K,
        (A.map C + (X : Polynomial K) • B.map C + (X ^ 2 : Polynomial K) • H).det =
          X ^ v * (C u + X * Q) := by
  classical
  let D : Matrix I I (Polynomial K) → Matrix I I (Polynomial K) := fun H i j ↦
    if s j then C ((B * U) i j) + X * (H * U.map C) i j
    else C ((A * U) i j) + X * C ((B * U) i j) + X ^ 2 * (H * U.map C) i j
  let d : Matrix I I K := fun i j ↦ if s j then (B * U) i j else (A * U) i j
  have hD0 (H : Matrix I I (Polynomial K)) : (D H).map (evalRingHom 0) = d := by
    apply Matrix.ext
    intro i j
    change (D H i j).eval 0 = d i j
    cases hs : s j <;> simp [D, d, hs]
  have hdet (H : Matrix I I (Polynomial K)) :
      (A.map C + (X : Polynomial K) • B.map C + (X ^ 2 : Polynomial K) • H).det *
          C U.det = X ^ v * (D H).det := by
    rw [C.map_det, ← Matrix.det_mul]
    change ((_ + _ + _) * U.map C).det = _
    have hm :
        (A.map C + (X : Polynomial K) • B.map C + (X ^ 2 : Polynomial K) • H) *
            U.map C = Matrix.of (fun i j ↦ (if s j then X else 1) * D H i j) := by
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
        ← Matrix.map_mul, ← Matrix.map_mul]
      apply Matrix.ext
      intro i j
      change C ((A * U) i j) + X * C ((B * U) i j) +
        X ^ 2 * (H * U.map C) i j = _
      cases hs : s j
      · simp [D, hs]
      · simp [D, hs, hA j hs, pow_two, mul_add, mul_assoc]
    rw [hm, Matrix.det_mul_row, hv]
  let u := d.det * U.det⁻¹
  refine ⟨u, mul_ne_zero hD (inv_ne_zero hU), fun H ↦ ?_⟩
  let P := (D H).det * C U.det⁻¹
  have hP0 : P.coeff 0 = u := by
    rw [coeff_zero_eq_eval_zero]
    change (evalRingHom 0) ((D H).det * C U.det⁻¹) = u
    rw [map_mul, (evalRingHom (0 : K)).map_det]
    simp only [coe_evalRingHom, eval_C]
    change ((D H).map (evalRingHom 0)).det * U.det⁻¹ = u
    rw [hD0]
  refine ⟨P.divX, ?_⟩
  have hsplit : C u + X * P.divX = P := by
    rw [add_comm, ← hP0]
    exact X_mul_divX_add P
  rw [hsplit]
  calc
    _ = (_ * C U.det) * C U.det⁻¹ := by
      rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hU, map_one, mul_one]
    _ = X ^ v * P := by rw [hdet, mul_assoc]

end LeadingDet

/-- The first jet induces an injection from the kernel to the cokernel.
All higher perturbations give the same nonzero leading determinant. -/
theorem leading_det (A B : Matrix I I K)
    (transverse : ∀ x y : I → K, A *ᵥ x = 0 → B *ᵥ x = A *ᵥ y → x = 0) :
    let v := Module.finrank K (LinearMap.ker A.mulVecLin)
    ∃ u : K, u ≠ 0 ∧ ∀ H : Matrix I I (Polynomial K),
      ∃ Q : Polynomial K,
        (A.map C + (X : Polynomial K) • (B.map C) + (X ^ 2 : Polynomial K) • H).det =
          X ^ v * (C u + X * Q) := by
  classical
  let p := LinearMap.ker A.mulVecLin
  obtain ⟨q, hq⟩ := p.exists_isCompl
  let P := p.projection q hq
  have hAP (x : I → K) : A *ᵥ P x = 0 :=
    Submodule.projection_apply_mem hq x
  let f := B.mulVecLin.comp P + A.mulVecLin
  have hf (x : I → K) (hx : f x = 0) : x = 0 := by
    change B *ᵥ P x + A *ᵥ x = 0 at hx
    have hPx : P x = 0 := transverse (P x) (-x) (hAP x) (by
      rw [Matrix.mulVec_neg]
      exact eq_neg_of_add_eq_zero_left hx)
    have hAx : A *ᵥ x = 0 := by simpa [hPx] using hx
    have hleft : P x = x := Submodule.projection_apply_of_mem_left hq hAx
    exact hleft.symm.trans hPx
  let b₀ := ((Module.finBasis K p).prod (Module.finBasis K q)).map
    (p.prodEquivOfIsCompl q hq)
  let e := b₀.indexEquiv (Pi.basisFun K I)
  let b := b₀.reindex e
  let s : I → Bool := fun j ↦ (e.symm j).isLeft
  have hbl (i : Fin (Module.finrank K p)) :
      b₀ (Sum.inl i) = ((Module.finBasis K p) i : I → K) := by
    simp [b₀, Submodule.coe_prodEquivOfIsCompl']
  have hbr (i : Fin (Module.finrank K q)) :
      b₀ (Sum.inr i) = ((Module.finBasis K q) i : I → K) := by
    simp [b₀, Submodule.coe_prodEquivOfIsCompl']
  have hPb (j : I) : P (b j) = if s j then b j else 0 := by
    rcases hs : e.symm j with i | i
    · simp [b, s, hs, hbl, P]
    · simp [b, s, hs, hbr, P]
  let U := (Pi.basisFun K I).toMatrix b
  have hU : U.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse
    (b.toMatrix_mul_toMatrix_flip (Pi.basisFun K I))
  have hUcol (M : Matrix I I K) (i j : I) : (M * U) i j = (M *ᵥ b j) i := by
    simp only [U, Matrix.mul_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    rfl
  have hA (j : I) (hs : s j = true) : A *ᵥ b j = 0 := by
    simpa [hPb, hs] using hAP (b j)
  have hD :
      (Matrix.of fun i j ↦ if s j then (B * U) i j else (A * U) i j).det ≠ 0 := by
    have heq : (Matrix.of fun i j ↦ if s j then (B * U) i j else (A * U) i j) =
        f.toMatrix' * U := by
      apply Matrix.ext
      intro i j
      rw [hUcol, LinearMap.toMatrix'_mulVec]
      change (if s j then (B * U) i j else (A * U) i j) = (f (b j)) i
      cases hs : s j
      · simp [f, hPb, hs, hUcol]
      · simp [f, hPb, hs, hUcol, hA j hs]
    rw [heq, Matrix.det_mul]
    refine mul_ne_zero (LeadingDet.det_ne_zero _ ?_) hU
    intro x hx
    exact hf x (by simpa using hx)
  have hv : (∏ j, if s j then (X : Polynomial K) else 1) =
      X ^ Module.finrank K p := by
    rw [← e.prod_comp]
    simp [s, Fintype.prod_sum_type]
  exact LeadingDet.factor A B U s (Module.finrank K p) hU
    (fun j hs i ↦ (hUcol A i j).trans (congrFun (hA j hs) i)) hD hv

end SectionConjecture.LogBound.PlaneAnchor

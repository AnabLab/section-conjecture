import SectionConjecture.LogBound.PlaneAnchor.LeadingDet
import SectionConjecture.LogBound.PlaneAnchor.SylvesterJet
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Basic.Complex.Basic

/-!
# A simple zero of the branch resultant

At a transverse double sheet the Sylvester matrix of `P` and `∂P/∂Y`, Taylor-expanded at the
abscissa `a`, has corank one at `t = 0` and a transverse first jet (`sylvester_jet`). By
`leading_det` its determinant then has a simple zero at `t = 0`, which is the statement that the
resultant has nonzero derivative at `a`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Polynomial

namespace SimpleResultant

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The polynomial obtained by applying `φ` to each coefficient. -/
noncomputable def coeffMap (φ : R → S) (f : R[X]) : S[X] :=
  ∑ k ∈ Finset.range (f.natDegree + 1), monomial k (φ (f.coeff k))

/-- The coefficients of `coeffMap φ f` are the images of those of `f`. -/
theorem coeff_coeffMap (φ : R → S) (h0 : φ 0 = 0) (f : R[X]) (k : ℕ) :
    (coeffMap φ f).coeff k = φ (f.coeff k) := by
  simp only [coeffMap, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), h0]

/-- Applying a map that fixes zero to the coefficients does not raise the degree. -/
theorem natDegree_coeffMap_le (φ : R → S) (h0 : φ 0 = 0) (f : R[X]) :
    (coeffMap φ f).natDegree ≤ f.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ by
    rw [coeff_coeffMap φ h0, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hk), h0]

/-- Applying a map that fixes zero to the entries of a Sylvester matrix. -/
theorem sylvester_map (φ : R → S) (h0 : φ 0 = 0) (f g : R[X]) (m n : ℕ) :
    (sylvester f g m n).map φ = sylvester (coeffMap φ f) (coeffMap φ g) m n := by
  ext i j
  induction j using Fin.addCases <;> simp [sylvester, apply_ite φ, coeff_coeffMap, h0]

/-- Evaluating the coefficientwise first Taylor coefficient. -/
theorem eval_coeffMap_taylor (P : ℂ[X][X]) (a b : ℂ) :
    (coeffMap (fun p ↦ (taylor a p).coeff 1) P).eval b =
      (P.eval (C b)).derivative.eval a := by
  have h0 : (fun p : ℂ[X] ↦ (taylor a p).coeff 1) 0 = 0 := by simp
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_coeffMap_le _ h0 P)),
    ← taylor_coeff_one, eval_eq_sum_range (p := P), map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_coeffMap _ h0, ← C_pow, taylor_mul, taylor_C, coeff_mul_C]

variable {K : Type} [Field K]

/-- A polynomial through its constant and linear coefficients. -/
theorem eq_jet (p : K[X]) : p = C (p.coeff 0) + X * C (p.coeff 1) + X ^ 2 * p.divX.divX := by
  have h1 := X_mul_divX_add p
  have h2 := X_mul_divX_add p.divX
  rw [coeff_divX] at h2
  linear_combination -h1 - X * h2

/-- A polynomial matrix whose constant term has corank one and a transverse first jet has a
determinant with nonzero linear coefficient. -/
theorem coeff_one_det_ne_zero {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I K[X])
    (A B : Matrix I I K) (hA : M.map (fun p ↦ p.coeff 0) = A)
    (hB : M.map (fun p ↦ p.coeff 1) = B)
    (hker : Module.finrank K (LinearMap.ker A.mulVecLin) = 1)
    (transverse : ∀ x y : I → K, A.mulVec x = 0 → B.mulVec x = A.mulVec y → x = 0) :
    M.det.coeff 1 ≠ 0 := by
  obtain ⟨u, hu, hH⟩ := leading_det A B transverse
  obtain ⟨Q, hQ⟩ := hH (M.map fun p ↦ p.divX.divX)
  have hM : M = A.map C + (X : K[X]) • B.map C +
      (X ^ 2 : K[X]) • M.map (fun p ↦ p.divX.divX) := by
    subst hA hB
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    exact eq_jet (M i j)
  rw [hM, hQ, hker]
  simpa using hu

end SimpleResultant

open SimpleResultant

/-- A transversal double sheet gives a simple zero of the branch resultant.
The outer variable is the ordinate. The inner variable is the abscissa. -/
theorem simple_resultant (P : Polynomial (Polynomial ℂ)) (a b : ℂ) (H J : Polynomial ℂ)
    (hP : P.map (evalRingHom a) = (X - C b) * H)
    (hQ : P.derivative.map (evalRingHom a) = (X - C b) * J)
    (full : ((X - C b) * H).natDegree = P.natDegree)
    (hH : H ≠ 0) (hb : H.eval b = 0) (hj : J.eval b ≠ 0)
    (cop : IsCoprime H J) (h₁ : (P.eval (C b)).derivative.eval a ≠ 0) :
    (P.resultant P.derivative P.natDegree (P.natDegree - 1)).derivative.eval a ≠ 0 := by
  set n := P.natDegree
  set φ : ℂ[X] → ℂ := fun p ↦ (taylor a p).coeff 1
  have h0 : φ 0 = 0 := by simp [φ]
  set f₁ := coeffMap φ P
  set g₁ := coeffMap φ P.derivative
  have hJ : J ≠ 0 := by rintro rfl; simp at hj
  have hD : (X - C b : ℂ[X]) ≠ 0 := X_sub_C_ne_zero b
  have hDJ : ((X - C b) * J).natDegree = n - 1 := by
    rw [← hQ, ← derivative_map, hP, natDegree_derivative, full]
  have hf : f₁.natDegree ≤ ((X - C b) * H).natDegree :=
    full ▸ natDegree_coeffMap_le φ h0 P
  have hg : g₁.natDegree ≤ ((X - C b) * J).natDegree :=
    hDJ ▸ (natDegree_coeffMap_le φ h0 _).trans (natDegree_derivative_le P)
  have ht : IsCoprime (X - C b) (H * g₁ - J * f₁) := by
    rw [(irreducible_X_sub_C b).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot.def, eval_sub,
      eval_mul, eval_mul, hb, zero_mul, zero_sub, neg_eq_zero, eval_coeffMap_taylor]
    exact mul_ne_zero hj h₁
  have hjet := sylvester_jet (X - C b) H J f₁ g₁ hD hH hJ cop ht hf hg
  dsimp only at hjet
  rw [full, hDJ, natDegree_X_sub_C] at hjet
  rw [← taylor_coeff_one, resultant]
  change ((taylorAlgHom a : ℂ[X] →ₐ[ℂ] ℂ[X]) _).coeff 1 ≠ 0
  rw [AlgHom.map_det]
  refine coeff_one_det_ne_zero _ _ _ ?_ ?_ hjet.1 hjet.2
  · rw [AlgHom.mapMatrix_apply, Matrix.map_map, ← hP, ← hQ, sylvester_map_map,
      RingHom.mapMatrix_apply]
    congr 1
    funext p
    simp [taylor_coeff_zero]
  · rw [AlgHom.mapMatrix_apply, Matrix.map_map]
    exact sylvester_map φ h0 _ _ _ _

end SectionConjecture.LogBound.PlaneAnchor.Comb

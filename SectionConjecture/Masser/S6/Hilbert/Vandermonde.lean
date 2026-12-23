import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.PowerBasis
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Norms as products over roots

Let `F ∈ R[X]` be monic of degree `e`, and let `M_g` be the matrix of multiplication by `g` on
`R[X]/(F)` in the basis `1, X, …, X^{e-1}`. If `φ : R → S` is a ring map and `ρ₁, …, ρ_e` are
roots of `φ(F)` with `ρ_j - ρ_i` a unit for `i < j`, then `φ(det M_g) = ∏ g^φ(ρ_i)`: with `V` the
Vandermonde matrix of the `ρ_i`, one has `V · φ(M_g) = diag(g^φ(ρ_i)) · V`.

When `F` is the minimal polynomial of a generator of a power basis, `det M_g` is the norm of
`g(x)`.
-/

open Polynomial

namespace SectionConjecture.Masser.Hilbert

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The matrix of multiplication by `g` on `R[X]/(F)` in the basis `1, X, …, X^{e-1}`. -/
def mulMatrix (F g : R[X]) (e : ℕ) : Matrix (Fin e) (Fin e) R :=
  Matrix.of fun i j => ((g * X ^ (j : ℕ)) %ₘ F).coeff i

lemma eval₂_eq_sum_fin (φ : R →+* S) {p : R[X]} {e : ℕ} (hp : p.natDegree < e) (x : S) :
    p.eval₂ φ x = ∑ i : Fin e, φ (p.coeff i) * x ^ (i : ℕ) := by
  rw [eval₂_eq_sum_range' φ hp, Fin.sum_univ_eq_sum_range (fun i => φ (p.coeff i) * x ^ i)]

theorem map_det_mulMatrix (φ : R →+* S) {F : R[X]} (hF : F.Monic) {e : ℕ}
    (he : F.natDegree = e) (he0 : 0 < e) (g : R[X]) (ρ : Fin e → S)
    (hρ : ∀ i, F.eval₂ φ (ρ i) = 0) (hρu : ∀ i j, i < j → IsUnit (ρ j - ρ i)) :
    φ (mulMatrix F g e).det = ∏ i, g.eval₂ φ (ρ i) := by
  have hF1 : F ≠ 1 := by
    rintro rfl
    rw [natDegree_one] at he
    omega
  set V := Matrix.vandermonde ρ
  have hV : V * (mulMatrix F g e).map φ = Matrix.diagonal (fun i => g.eval₂ φ (ρ i)) * V := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [V, Matrix.vandermonde_apply, Matrix.map_apply, mulMatrix, Matrix.of_apply]
    have hlt := natDegree_modByMonic_lt (g * X ^ (j : ℕ)) hF hF1
    rw [he] at hlt
    have := eval₂_eq_sum_fin φ hlt (ρ i)
    rw [eval₂_modByMonic_eq_self_of_root (hρ i), eval₂_mul, eval₂_X_pow] at this
    rw [this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hdetV : IsUnit V.det := by
    rw [Matrix.det_vandermonde]
    exact IsUnit.prod_iff.mpr fun i _ => IsUnit.prod_iff.mpr fun j hj =>
      hρu i j (Finset.mem_Ioi.mp hj)
  have := congrArg Matrix.det hV
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at this
  rw [RingHom.map_det]
  exact hdetV.mul_left_cancel (this.trans (mul_comm _ _))

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra R K] [Algebra R L]
  [IsScalarTower R K L]

/-- For a power basis with generator `x` of minimal polynomial `F`, the matrix of
multiplication by `g(x)` is `M_g`. -/
lemma leftMulMatrix_aeval (pb : PowerBasis K L) {F : R[X]} (hF : F.Monic)
    (hFx : aeval pb.gen F = 0) (he : F.natDegree = pb.dim) (g : R[X]) :
    Algebra.leftMulMatrix pb.basis (aeval pb.gen g) =
      (mulMatrix F g pb.dim).map (algebraMap R K) := by
  classical
  have hF1 : F ≠ 1 := fun h => by
    have := pb.dim_pos
    rw [h, natDegree_one] at he
    omega
  ext i j
  rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  simp only [PowerBasis.coe_basis]
  rw [← aeval_X_pow (R := R), ← map_mul, ← aeval_modByMonic_eq_self_of_root hFx]
  have hlt := natDegree_modByMonic_lt (g * X ^ (j : ℕ)) hF hF1
  rw [he] at hlt
  set p := (g * X ^ (j : ℕ)) %ₘ F
  have hp : aeval pb.gen p = ∑ l : Fin pb.dim, algebraMap R K (p.coeff l) • pb.basis l := by
    rw [aeval_def, eval₂_eq_sum_fin _ hlt]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [PowerBasis.coe_basis, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  rw [hp, pb.basis.repr_sum_self]
  simp [mulMatrix, p]

lemma algebraMap_det_mulMatrix (pb : PowerBasis K L) {F : R[X]} (hF : F.Monic)
    (hFx : aeval pb.gen F = 0) (he : F.natDegree = pb.dim) (g : R[X]) :
    algebraMap R K (mulMatrix F g pb.dim).det = Algebra.norm K (aeval pb.gen g) := by
  rw [Algebra.norm_eq_matrix_det pb.basis, leftMulMatrix_aeval pb hF hFx he, RingHom.map_det]
  rfl

end

end SectionConjecture.Masser.Hilbert

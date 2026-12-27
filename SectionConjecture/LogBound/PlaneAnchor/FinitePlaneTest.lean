import SectionConjecture.LogBound.PlaneAnchor.IndependentColumns
import SectionConjecture.LogBound.PlaneAnchor.PrimitiveBound

/-!
# A finite test on the numerators of affine columns

A coordinate function of the inverse of a column matrix can be applied
after reducing modulo the plane equation. It is enough to test that it
annihilates the exact columns and the multiples of the equation in the
specified finite ranges. No uniform bound on arbitrary representatives
of a regular function is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry MvPolynomial PlaneAnchor.Adjoint
open OAI.NumberTheory.Transcendence

private abbrev Poly₂ := MvPolynomial (Fin 2) ℂ

private theorem kills_of_monomials (L : Poly₂ →ₗ[ℂ] ℂ) {N : ℕ}
    (hl : ∀ e : Fin 2 →₀ ℕ, e.degree ≤ N → L (monomial e 1) = 0)
    {H : Poly₂} (hh : H.totalDegree ≤ N) : L H = 0 := by
  rw [H.as_sum, map_sum]
  apply Finset.sum_eq_zero
  intro e he
  have h := hl e ((le_totalDegree he).trans hh)
  have hm : monomial e (H.coeff e) = H.coeff e • monomial e (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, h, smul_zero]

/-- Apply the two partial derivatives in the direction tangent to the equation. -/
def tangentNumerator (F : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ where
  toFun H := pderiv 0 H * pderiv 1 F - pderiv 1 H * pderiv 0 F
  map_add' x y := by simp only [map_add, add_mul]; ring
  map_smul' r x := by
    simp only [RingHom.id_apply, smul_eq_C_mul, pderiv_C_mul]
    ring

/-- Finite row tests sufficient for the final hypothesis of
`Readings.isUnit_of_plane`. The degree of the primitive is bounded by
`N`, so the multiplier of the equation has degree at most `N - 2`. -/
theorem plane_test_of_monomials {n : Type} [Fintype n] [DecidableEq n]
    (Y : SchFT ℂ) (x y : Γ(Y.X, ⊤)) (F : MvPolynomial (Fin 2) ℂ)
    (rel : RingHom.ker (planeEval Y x y) = Ideal.span {F})
    {d N : ℕ} (hd : 2 ≤ d) (hn : 0 < N) (hf : F.totalDegree = d)
    (hd' : (atInfinity (homogeneousComponent d F)).natDegree = d)
    (hu : IsUnit (AdjoinRoot.mk (atInfinity (homogeneousComponent d F))
      (Polynomial.derivative (atInfinity (homogeneousComponent d F)))))
    (A : n → MvPolynomial (Fin 2) ℂ) (ha : ∀ i, (A i).totalDegree ≤ N + d - 2)
    (L : n → MvPolynomial (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (left : ∀ i j, L i (A j) = if j = i then 1 else 0)
    (mult : ∀ i (e : Fin 2 →₀ ℕ), e.degree ≤ N - 2 → L i (F * monomial e 1) = 0)
    (exactCol : ∀ i (e : Fin 2 →₀ ℕ), e.degree ≤ N →
      L i (tangentNumerator F (monomial e 1)) = 0)
    (c : n → ℂ) (H : MvPolynomial (Fin 2) ℂ)
    (hc : ∑ k, Sp.adj Y.π (c k) * planeEval Y x y (A k) =
      planeEval Y x y (pderiv 0 H * pderiv 1 F - pderiv 1 H * pderiv 0 F)) :
    ∀ k, c k = 0 := by
  let P := ∑ k, c k • A k
  have hp : P.totalDegree ≤ N + d - 2 :=
    totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans (ha i)
  have he : F ∣ tangentNumerator F H - P := by
    rw [← Ideal.mem_span_singleton, ← rel, RingHom.mem_ker, map_sub, sub_eq_zero]
    simp only [P, smul_eq_C_mul, planeEval, map_sum, map_mul, eval₂Hom_C]
    exact hc.symm
  obtain ⟨B, hb, Q, hQ⟩ := bounded_plane_primitive hf hd hd' hu hp ⟨H, he⟩
  have hq : Q.totalDegree ≤ N - 2 := by
    by_cases hz : Q = 0
    · simp [hz]
    have hF : F ≠ 0 := by
      intro h0
      rw [h0, totalDegree_zero] at hf
      omega
    have hh : (F * Q).totalDegree ≤ N + d - 2 := by
      rw [← hQ]
      exact (totalDegree_sub _ _).trans (max_le (top_jacobian hn (by omega) hb hf.le).1 hp)
    rw [totalDegree_mul_of_isDomain hF hz, hf] at hh
    omega
  intro i
  have hm : L i (F * Q) = 0 :=
    kills_of_monomials ((L i).comp (LinearMap.mul ℂ _ F)) (mult i) hq
  have ht : L i (tangentNumerator F B) = 0 :=
    kills_of_monomials ((L i).comp (tangentNumerator F)) (exactCol i) hb
  rw [← hQ, map_sub, sub_eq_zero] at hm
  have hz : L i P = 0 := hm.symm.trans ht
  simpa [P, map_sum, left] using hz

end SectionConjecture.LogBound.PlaneTest

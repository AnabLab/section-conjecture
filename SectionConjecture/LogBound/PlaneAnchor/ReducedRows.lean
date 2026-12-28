import SectionConjecture.LogBound.PlaneAnchor.FinitePlaneTest
import SectionConjecture.LogBound.PlaneAnchor.FilteredIndex

/-! # Remainder coordinates for the finite plane test

After reduction modulo the plane equation, it suffices to test exact
columns on nonconstant monomials of ordinate degree less than d. This
keeps the same column indices on the central and punctured fibres.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open MvPolynomial PlaneAnchor.Adjoint

private abbrev Polys := MvPolynomial (Fin 2) ℂ

/-- Properties of the filtered remainder from #3504 used in the tests. -/
structure Reduces (F : MvPolynomial (Fin 2) ℂ) (d : ℕ)
    (ρ : Polys →ₗ[ℂ] Polys) : Prop where
  small : ∀ H, (ρ H).degreeOf 1 < d
  bound : ∀ H, (ρ H).totalDegree ≤ H.totalDegree
  fix : ∀ H, H.degreeOf 1 < d → ρ H = H
  ker : ∀ H, ρ H = 0 ↔ F ∣ H
  exactCol : ∀ H, ρ (tangentNumerator F (ρ H)) = ρ (tangentNumerator F H)

variable {F : Polys} {ρ : Polys →ₗ[ℂ] Polys} {d N : ℕ}

/-- Reduction of a tangent numerator only needs the monomials of the
reduced primitive. Its constant term makes no contribution. -/
theorem Reduces.vanish (h : Reduces F d ρ) (L : Polys →ₗ[ℂ] ℂ)
    (hx : ∀ e : Primitives d N, L (ρ (tangentNumerator F (monomial e.val 1))) = 0)
    (H : Polys) (hh : H.totalDegree ≤ N) :
    L (ρ (tangentNumerator F H)) = 0 := by
  rw [← h.exactCol, (ρ H).as_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro e he
  by_cases hz : e = 0
  · subst e
    have hm : monomial (0 : Fin 2 →₀ ℕ) ((ρ H).coeff 0) = C ((ρ H).coeff 0) := rfl
    simp [hm, tangentNumerator]
  have hm : monomial e ((ρ H).coeff e) = (ρ H).coeff e • monomial e (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  let i : Primitives d N := ⟨e, ⟨(le_totalDegree he).trans ((h.bound H).trans hh),
    (monomial_le_degreeOf 1 he).trans_lt (h.small H)⟩, hz⟩
  rw [hm, map_smul, map_smul, map_smul, hx i, smul_zero]

/-- Read the rows of a left inverse on the reduced exact and projective
columns. The resulting functionals have the three properties required
by `plane_test_of_monomials`. -/
theorem Reduces.functionals (h : Reduces F d ρ)
    {n : Type} [DecidableEq n] (A : n → Polys) (L : n → Polys →ₗ[ℂ] ℂ)
    (left : ∀ i j, L i (ρ (A j)) = if j = i then 1 else 0)
    (hx : ∀ i (e : Primitives d N), L i (ρ (tangentNumerator F (monomial e.val 1))) = 0) :
    ∃ M : n → Polys →ₗ[ℂ] ℂ, (∀ i j, M i (A j) = if j = i then 1 else 0) ∧
      (∀ i (e : Fin 2 →₀ ℕ), e.degree ≤ N - 2 → M i (F * monomial e 1) = 0) ∧
      ∀ i (e : Fin 2 →₀ ℕ), e.degree ≤ N →
        M i (tangentNumerator F (monomial e 1)) = 0 := by
  refine ⟨fun i => (L i).comp ρ, left, ?_, ?_⟩
  · intro i e _
    rw [LinearMap.comp_apply, (h.ker _).mpr (dvd_mul_right _ _), map_zero]
  · intro i e he
    exact h.vanish (L i) (hx i) _ ((totalDegree_monomial_le _ _).trans he)

end SectionConjecture.LogBound.PlaneTest

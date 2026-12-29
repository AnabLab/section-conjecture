import SectionConjecture.LogBound.PlaneAnchor.SquareTests

/-! # Specializing the determinant of plane numerators

Reduction may be performed over the parameter ring first. After any
specialization we can use any remainder on that fibre. In particular the
determinant along the central face only sees the central polynomials.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open MvPolynomial PlaneAnchor.Adjoint

variable {R S : Type} [CommRing R] [CommRing S] {n : Type} {d N : ℕ}

/-- Reduction commutes with specialization by the uniqueness of the
reduced representative on the target. -/
theorem specialize_remainder (σ : R →+* S)
    {F : MvPolynomial (Fin 2) R}
    {ρ : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R}
    {τ : MvPolynomial (Fin 2) S →ₗ[S] MvPolynomial (Fin 2) S}
    (small : ∀ H, (ρ H).degreeOf 1 < d)
    (congr : ∀ H, F ∣ H - ρ H)
    (fix : ∀ H, H.degreeOf 1 < d → τ H = H)
    (ker : ∀ H, τ H = 0 ↔ MvPolynomial.map σ F ∣ H)
    (H : MvPolynomial (Fin 2) R) :
    MvPolynomial.map σ (ρ H) = τ (MvPolynomial.map σ H) := by
  have hl : (MvPolynomial.map σ (ρ H)).degreeOf 1 ≤ (ρ H).degreeOf 1 := by
    rw [degreeOf_eq_sup, degreeOf_eq_sup]
    exact Finset.sup_mono (support_map_subset _ _)
  have he := (ker _).mpr (map_dvd (MvPolynomial.map σ) (congr H))
  rw [map_sub, map_sub, fix _ (hl.trans_lt (small H)), sub_eq_zero] at he
  exact he.symm

variable [Fintype n] [DecidableEq n]

/-- The same monomial rows and columns can be used at every mark. -/
theorem specialize_matrix (σ : R →+* S)
    {F : MvPolynomial (Fin 2) R}
    {ρ : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R}
    {τ : MvPolynomial (Fin 2) S →ₗ[S] MvPolynomial (Fin 2) S}
    (small : ∀ H, (ρ H).degreeOf 1 < d)
    (congr : ∀ H, F ∣ H - ρ H)
    (fix : ∀ H, H.degreeOf 1 < d → τ H = H)
    (ker : ∀ H, τ H = 0 ↔ MvPolynomial.map σ F ∣ H)
    (A : n → MvPolynomial (Fin 2) R) (e : ColumnIndex d N n ≃ Terms d (N + d - 2)) :
    σ.mapMatrix (planeMatrix F ρ A e) =
      planeMatrix (MvPolynomial.map σ F) τ (MvPolynomial.map σ ∘ A) e := by
  ext i j
  change σ ((reducedColumn F ρ A d N j).coeff (e i).val) =
    (reducedColumn (MvPolynomial.map σ F) τ (MvPolynomial.map σ ∘ A) d N j).coeff (e i).val
  rw [← coeff_map]
  unfold reducedColumn
  rw [specialize_remainder σ small congr fix ker]
  rcases j with (j | j) | j <;>
    simp only [Sum.elim_inl, Sum.elim_inr, auxColumn, Function.comp_apply, ← pderiv_map,
      map_sub, map_mul, map_monomial, map_one]

/-- When the equation and the corrected columns restrict to a prescribed
face, the same is true of the determinant. Neither a compatible choice of
division algorithm nor a choice of pole labels is required. -/
theorem restrict_det (σ : R →+* S)
    {F : MvPolynomial (Fin 2) R} {G : MvPolynomial (Fin 2) S}
    {ρ : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R}
    {τ : MvPolynomial (Fin 2) S →ₗ[S] MvPolynomial (Fin 2) S}
    (small : ∀ H, (ρ H).degreeOf 1 < d)
    (congr : ∀ H, F ∣ H - ρ H)
    (fix : ∀ H, H.degreeOf 1 < d → τ H = H)
    (ker : ∀ H, τ H = 0 ↔ G ∣ H)
    {A : n → MvPolynomial (Fin 2) R} {B : n → MvPolynomial (Fin 2) S}
    (hF : MvPolynomial.map σ F = G) (hA : ∀ i, MvPolynomial.map σ (A i) = B i)
    (e : ColumnIndex d N n ≃ Terms d (N + d - 2)) :
    σ (planeMatrix F ρ A e).det = (planeMatrix G τ B e).det := by
  subst G
  rw [RingHom.map_det, specialize_matrix σ small congr fix ker,
    show MvPolynomial.map σ ∘ A = B from funext hA]

end SectionConjecture.LogBound.PlaneTest

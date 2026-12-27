import SectionConjecture.LogBound.PlaneAnchor.MatrixSpecialization

/-! # The determinant open gives invertibility of the period readings

The determinant is computed on the parameter ring. At a mark we only
need the specialized equation, the chosen affine representatives and
a filtered remainder as in #3504. The test uses the original marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial PlaneAnchor.Adjoint
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo LogFam

/-- Use a single determinant over the parameter ring to test the period
matrix of the prescribed affine forms, before choosing a projective basis. -/
theorem Readings.isUnit_of_det [Comparison]
    {B : Hall} {X U : Cell (SchFT B.A)} {n : Type} [Fintype n] [DecidableEq n]
    (j : U ⟶ X) (m : Marking B n X 1) (a : n → U.HN 1) (r : Readings j m a)
    (s : B.Mark) [IsAffine (r.fib s).Y.X]
    {R : Type} [CommRing R] (σ : R →+* ℂ)
    {d N : ℕ} (hd : 2 ≤ d) (hn : 0 < N)
    (G : MvPolynomial (Fin 2) R) (P : n → MvPolynomial (Fin 2) R)
    (τ : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R)
    (small : ∀ H, (τ H).degreeOf 1 < d) (congr : ∀ H, G ∣ H - τ H)
    (e : ColumnIndex d N n ≃ Terms d (N + d - 2))
    (det : σ (planeMatrix G τ P e).det ≠ 0) :
    let V := (r.fib s).Y
    let F := MvPolynomial.map σ G
    let A := MvPolynomial.map σ ∘ P
    ∀ (_ : ∀ z, V.π.rdim z = 1) (x y : Γ(V.X, ⊤))
      (_ : Function.Surjective (planeEval V x y))
      (_ : RingHom.ker (planeEval V x y) = Ideal.span {F})
      (_ : IsCoprime (planeEval V x y (pderiv 1 F)) (-planeEval V x y (pderiv 0 F)))
      (w : (rd (Sp.adj V.π)).cdga.Piece 1)
      (_ : (rd (Sp.adj V.π)).dx₁ x = planeEval V x y (pderiv 1 F) • w)
      (_ : (rd (Sp.adj V.π)).dx₁ y = (-planeEval V x y (pderiv 0 F)) • w)
      (_ : ∀ k, (r.forms s k).ω = (toNΓ V).f 1 (planeEval V x y (A k) • w))
      (_ : F.totalDegree = d)
      (_ : (atInfinity (homogeneousComponent d F)).natDegree = d)
      (_ : IsUnit (AdjoinRoot.mk (atInfinity (homogeneousComponent d F))
        (Polynomial.derivative (atInfinity (homogeneousComponent d F)))))
      (_ : ∀ k, (A k).totalDegree ≤ N + d - 2)
      (ρ : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ)
      (_ : Reduces F d ρ), IsUnit (r.matrix j m a s) := by
  intro V F A dim x y gen rel cop w hx hy hw hf hd' hu ha ρ hρ
  have hdet : IsUnit (planeMatrix F ρ A e).det := by
    rw [← restrict_det σ small congr hρ.fix hρ.ker (A := P) (B := A) rfl (fun _ => rfl) e]
    exact isUnit_iff_ne_zero.mpr det
  obtain ⟨L, left, mult, exactCol⟩ := hρ.functionals_of_det hd hn hf ha e hdet
  exact r.isUnit_of_plane j m a s dim x y F gen rel cop w hx hy
    (fun k => planeEval V x y (A k)) hw
    (plane_test_of_monomials V x y F rel hd hn hf hd' hu A ha L left mult exactCol)

end SectionConjecture.LogBound.PlaneTest

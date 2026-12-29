import SectionConjecture.LogBound.PlaneAnchor.AffinePrimitive
import SectionConjecture.LogBound.PlaneAnchor.AffineReadings
import SectionConjecture.LogBound.PlaneAnchor.ExactCoordinate

/-! # A polynomial test for the period matrix

On the smooth affine plane fibre, the relations among the cohomology classes
of normalized forms are exactly the combinations whose numerator is a
Jacobian modulo the plane equation. This tests the matrix at a mark before
a de Rham basis of the complete curve has been chosen.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo LogFam

variable (Y : SchFT ℂ) [IsAffine Y.X] [Smooth Y.π] (hd : ∀ z, Y.π.rdim z = 1)
    (x y : Γ(Y.X, ⊤)) (F : MvPolynomial (Fin 2) ℂ)
    (gen : Function.Surjective (planeEval Y x y))
    (rel : RingHom.ker (planeEval Y x y) = Ideal.span {F})
    (cop : IsCoprime (planeEval Y x y (pderiv 1 F)) (-planeEval Y x y (pderiv 0 F)))
    (w : (rd (Sp.adj Y.π)).cdga.Piece 1)
    (hx : (rd (Sp.adj Y.π)).dx₁ x = planeEval Y x y (pderiv 1 F) • w)
    (hy : (rd (Sp.adj Y.π)).dx₁ y = (-planeEval Y x y (pderiv 0 F)) • w)

include hd gen rel cop hx hy in
/-- The polynomial exactness test on the actual affine cohomology classes. -/
theorem plane_relation_iff {n : Type} [Fintype n] (A : n → Γ(Y.X, ⊤)) (c : n → ℂ) :
    (∑ k, c k • ((NΓ ℂ).obj (op Y)).cl ((toNΓ Y).f 1 (A k • w))) = 0 ↔
      ∃ H : MvPolynomial (Fin 2) ℂ,
        ∑ k, Sp.adj Y.π (c k) * A k =
          planeEval Y x y (pderiv 0 H * pderiv 1 F - pderiv 1 H * pderiv 0 F) := by
  let S := (NΓ ℂ).obj (op Y)
  have : Subsingleton (S.E (1 + 1)) :=
    NΓ_subsingleton_high Y (fun z ↦ by rw [hd z]; decide)
  have cy (v : S.E 1) : S.Cycle v := Subsingleton.elim _ _
  let L : Γ(Y.X, ⊤) →+ S.H 1 := {
    toFun z := S.cl ((toNΓ Y).f 1 (z • w))
    map_zero' := by rw [zero_smul, map_zero, Cx.cl_zero]
    map_add' z z' := by rw [add_smul, map_add, Cx.cl_add (cy _) (cy _)] }
  have hL (i : n) : L (Sp.adj Y.π (c i) * A i) =
      c i • S.cl ((toNΓ Y).f 1 (A i • w)) := by
    change S.cl ((toNΓ Y).f 1 ((Sp.adj Y.π (c i) * A i) • w)) = _
    rw [mul_smul, toNΓ_smul, Cx.cl_smul _ (cy _)]
  rw [← plane_primitive_iff Y x y F gen rel cop w hx hy, ← affine_primitive_iff Y hd,
    map_eq_zero_iff _ (Ninto_qiso_affine Y 1).injective]
  change _ ↔ L (∑ k, Sp.adj Y.π (c k) * A k) = 0
  simp only [map_sum, hL, S]

/-- A polynomial test for a unit period matrix at one mark. Both the equations
and the comparison of forms are imposed on the same fibre as the readings. -/
theorem Readings.isUnit_of_plane [Comparison]
    {B : Hall} {X U : Cell (SchFT B.A)} {n : Type} [Fintype n] [DecidableEq n]
    (j : U ⟶ X) (m : Marking B n X 1) (a : n → U.HN 1) (r : Readings j m a)
    (s : B.Mark) [IsAffine (r.fib s).Y.X] :
    let V := (r.fib s).Y
    ∀ (_ : ∀ z, V.π.rdim z = 1) (x y : Γ(V.X, ⊤)) (F : MvPolynomial (Fin 2) ℂ)
      (_ : Function.Surjective (planeEval V x y))
      (_ : RingHom.ker (planeEval V x y) = Ideal.span {F})
      (_ : IsCoprime (planeEval V x y (pderiv 1 F)) (-planeEval V x y (pderiv 0 F)))
      (w : (rd (Sp.adj V.π)).cdga.Piece 1)
      (_ : (rd (Sp.adj V.π)).dx₁ x = planeEval V x y (pderiv 1 F) • w)
      (_ : (rd (Sp.adj V.π)).dx₁ y = (-planeEval V x y (pderiv 0 F)) • w)
      (A : n → Γ(V.X, ⊤))
      (_ : ∀ k, (r.forms s k).ω = (toNΓ V).f 1 (A k • w))
      (_ : ∀ (c : n → ℂ) (H : MvPolynomial (Fin 2) ℂ),
        ∑ k, Sp.adj V.π (c k) * A k =
          planeEval V x y (pderiv 0 H * pderiv 1 F - pderiv 1 H * pderiv 0 F) →
        ∀ k, c k = 0), IsUnit (r.matrix j m a s) := by
  intro V hd x y F gen rel cop w hx hy A hw test
  have : Smooth V.π := (r.fib s).smooth
  apply Readings.isUnit_of_affine
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  simp only [hw] at hc
  obtain ⟨H, hH⟩ := (plane_relation_iff V hd x y F gen rel cop w hx hy A c).mp hc
  exact test c H hH

end SectionConjecture.LogBound.PlaneTest

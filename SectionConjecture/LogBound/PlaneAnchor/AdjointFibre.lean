import SectionConjecture.LogBound.PlaneAnchor.AdjointRank
import SectionConjecture.LogBound.PlaneAnchor.AdjointReduction
import SectionConjecture.LogBound.PlaneAnchor.AdjointDegree
import SectionConjecture.LogBound.PlaneAnchor.AdjointLower

/-!
# The affine test before choosing the projective indexing

Apply the determinant criterion on one complex fibre. The same independent
classes are used for the preliminary size bound and for the basis test
after a bijection of indices is fixed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial PlaneAnchor PlaneAnchor.Adjoint
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo LogFam

variable {d : ℕ} {F : MvPolynomial (Fin 3) ℂ}

/-- The test at infinity, with resultant degrees fixed in advance. -/
def goodInfinity (F : MvPolynomial (Fin 3) ℂ) (d : ℕ) : Prop :=
  IsUnit (eval ![1, 0, 0] F *
    Polynomial.resultant (far F) (far F).derivative d (d - 1))

variable (N : Splits F d) (hd : 3 ≤ d) (hF : F.IsHomogeneous d)
    (good : goodInfinity F d)
    (Y : SchFT ℂ) [IsAffine Y.X] [Smooth Y.π] (dim : ∀ y, Y.π.rdim y = 1)
    (x y : Γ(Y.X, ⊤))
    (gen : Function.Surjective (planeEval Y x y))
    (rel : RingHom.ker (planeEval Y x y) = Ideal.span {dehom F})
    (cop : IsCoprime (planeEval Y x y (pderiv 1 (dehom F)))
      (-planeEval Y x y (pderiv 0 (dehom F))))
    (w : (rd (Sp.adj Y.π)).cdga.Piece 1)
    (hx : (rd (Sp.adj Y.π)).dx₁ x = planeEval Y x y (pderiv 1 (dehom F)) • w)
    (hy : (rd (Sp.adj Y.π)).dx₁ y = (-planeEval Y x y (pderiv 0 (dehom F))) • w)

include hd hF good dim gen rel cop hx hy

/-- Independence on the smooth affine fibre. This statement has no
marking and requires no prior dimension calculation on the curve. -/
theorem adjoint_independent :
    LinearIndependent ℂ fun i =>
      ((NΓ ℂ).obj (op Y)).cl ((toNΓ Y).f 1 (planeEval Y x y (frameColumn N i) • w)) := by
  have h₂ : 2 ≤ d := by omega
  have h₀ : 0 < d := by omega
  unfold goodInfinity at good
  obtain ⟨top, res⟩ := IsUnit.mul_iff.mp good
  obtain ⟨hf, hc, dg, unit⟩ := adjoint_degree h₀ F hF top.ne_zero
  have lead : atInfinity (homogeneousComponent d (dehom F)) = far F := affine_leading hF
  have hd' : (atInfinity (homogeneousComponent d (dehom F))).natDegree = d := by
    rw [lead]
    exact dg
  have hu : IsUnit (AdjoinRoot.mk (atInfinity (homogeneousComponent d (dehom F)))
      (Polynomial.derivative (atInfinity (homogeneousComponent d (dehom F))))) := by
    rw [lead]
    exact unit res
  obtain ⟨ρ, hρ⟩ := adjoint_reduction h₀ (dehom F) hf.le hc
  obtain ⟨e⟩ := square_size (n := FrameLabels d) h₂ (le_refl d) (by
    unfold FrameLabels
    rw [Fintype.card_sum, ← two_mul, twice_card_adjoints d hd])
  obtain ⟨L, left, mult, exactCol⟩ :=
    hρ.functionals_of_det h₂ h₀ hf (frame_bound N hF) e
      (adjoint_det N hd hF hf dg (unit res) hρ e)
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  obtain ⟨P, hp⟩ := (plane_relation_iff Y dim x y (dehom F) gen rel cop w hx hy
    (fun i => planeEval Y x y (frameColumn N i)) c).mp h
  exact plane_test_of_monomials Y x y (dehom F) rel h₂ h₀ hf hd' hu
    (frameColumn N) (frame_bound N hF) L left mult exactCol c P hp

/-- Lower bound for the original marking, before a choice of indexing.
The columns are supplied as projective lifts with the indicated affine
restrictions on this single fibre. -/
theorem adjoint_lower [Comparison] {H : Hall}
    {X U : Cell (SchFT H.A)} {n : Type} [Fintype n] [DecidableEq n]
    (j : U ⟶ X) (m : Marking H n X 1) (s : H.Mark)
    (v : Cell.Along (Cell.single Y) U (Sp.map (H.eval s)))
    (z : FrameLabels d → X.HN 1)
    (rep : ∀ k, (Cell.single Y).fromN 1 (v.pullN 1 (Cell.pullN 1 j (z k))) =
      Y.formsD 1 (((NΓ ℂ).obj (op Y)).cl
        ((toNΓ Y).f 1 (planeEval Y x y (frameColumn N k) • w)))) :
    Fintype.card (FrameLabels d) ≤ Fintype.card n :=
  AffineReadings.card_le j m s Y v z _ rep
    (adjoint_independent N hd hF good Y dim x y gen rel cop w hx hy)

end SectionConjecture.LogBound.PlaneTest

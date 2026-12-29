import SectionConjecture.LogBound.PlaneAnchor.FormOpen
import SectionConjecture.LogBound.PlaneAnchor.UniversalSmooth
import SectionConjecture.LogBound.PlaneAnchor.UniversalCurve
import SectionConjecture.LogBound.PlaneAnchor.PencilModels
import SectionConjecture.LogBound.PlaneAnchor.PlaneSmoothing
import SectionConjecture.LogBound.PlaneAnchor.CurveMarkData

/-!
# The marked smoothing and its universal family

The coefficient on the punctured time chart and the Fermat loops
are taken on the same family. The loop comparison uses the marked
cartesian map to the universal plane, even if some of its fibres
are outside the image of the working chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type}
    {d : ℕ} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option (Terms d)) S.A}

/-- Start from the actual coefficient map of the pencil. Its pullback
has the hypotheses for the marking of a smooth curve. The comparison
to the rotation family is retained for any section on this curve. -/
theorem star_curve [Current] [BettiMarkingLaws]
    (P : PlaneChart S z F) (a b : Terms d → S.A)
    (A : Plain E (Terms d)) (hd : 3 ≤ d) (ht : A.poly = test d E)
    (c : Hom P.star.U.H A.H) (hc : ∀ i, c.ψ (A.X i) = P.star.loc.ψ (pencil P a b i)) :
    let V := model (P.star.loc.ψ ∘ pencil P a b)
    Smooth V.π ∧ GeometricallyConnected V.π ∧ (∀ x, V.π.rdim x = 1) ∧
      Compatible (Cell.single V.sft) ∧
      ∀ {n : Type} [Fintype n] [DecidableEq n] {Y : Panel 2 S.H n}
        (B : PlaneSection P Y), B.curve = V.sft → Nonempty (PlaneSmoothing B A) := by
  intro V
  obtain ⟨A', p, ht', he⟩ := exists_fermat E hd
  have eq : A' = A := by
    cases A'
    cases A
    rw [Plain.mk.injEq]
    exact ht'.trans ht.symm
  subst A'
  have sm := smooth_universal A hd ht
  obtain ⟨con, dim⟩ := universal_curve A p hd he sm
  obtain ⟨u, -, sv, gv, dv⟩ := star_model P a b A c hc sm con dim
  have : Smooth (universal A).π := sm
  have : IsProper (universal A).π := inferInstanceAs (IsProper (model A.X).π)
  have : Smooth V.sft.π := sv
  have : IsProper V.sft.π := inferInstanceAs (IsProper V.π)
  refine ⟨sv, gv, dv, Compatible.single (SnPair.compact V.sft), ?_⟩
  intro n _ _ Y B e
  refine ⟨{ degree := hd
            smooth := sm
            stiff := BettiMarkingLaws.solid (Compatible.single (SnPair.compact (universal A)))
            a := a
            b := b
            c := c
            coeff := hc
            cart := ?_
            fermat := p
            equation := he }⟩
  rw [e]
  exact u

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

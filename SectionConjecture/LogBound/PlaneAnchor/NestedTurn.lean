import SectionConjecture.LogBound.PlaneAnchor.StraightSection
import SectionConjecture.LogBound.PlaneAnchor.MarkedShift

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart.ZeroSection

open AlgebraicGeometry MvPolynomial
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Jacobi
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

local notation "axis₀" => OAI.AlgebraicGeometry.ZilberPink.Transport.splice

/-- A single marked turn on the outer circle gives the same rational
shift on all inner circles, starting at the actual lifted points of the
positive ray. C2.5 of #2721 for trperiod, Lemma `lem:gen`. -/
theorem nested_turn [BettiMarkingLaws]
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι τ : Type} [Finite τ]
    {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    [Finite ι] {P : PlaneChart S z F} (D : P.ZeroSection) (x : S.H.Pt)
    (d : MarkedRay P.star.U.H (P.sectionEdge D.ρ D.h0 D.s) x.toRingHom)
    {n : Type} [Fintype n] [DecidableEq n] {X : Cell (SchFT P.star.U.H.A)}
    (w : Marking P.star.U.H n X 1) (hX : Compatible X) (M : Matrix n n ℚ)
    (hc : ContinuousOn d.ray.z (Set.Ioi 0))
    (hloc : ∀ i : I, 0 < i → P.coords (P.star.U.H.loc (d.lift i)) =
      eval₂Hom x.toRingHom (axis₀ (0 : τ → ℂ) (Puiseux.q (d.ray.z i))))
    (ok : ∀ i : I, 0 < i → ∀ j : I,
      eval₂ x.toRingHom (axis₀ (0 : τ → ℂ) (Puiseux.q (d.ray.z i + (j : ℂ)))) F ≠ 0)
    {t : P.star.U.H.Mark} (a : Path (d.lift 1) t)
    (ha : ∀ j, P.coords (P.star.U.H.loc (a j)) =
      eval₂Hom x.toRingHom (axis₀ (0 : τ → ℂ) (Puiseux.q (d.ray.z 1 + (j : ℂ)))))
    (e : P.star.U.H.loc (d.lift 1) = P.star.U.H.loc t)
    (shift : ∀ i, Marking.remark e (w.b (d.lift 1) i) = ∑ l, M l i • w.b t l) :
    ∀ i : I, 0 < i → ∃ (u : P.star.U.H.Mark) (γ : Path (d.lift i) u)
      (h : P.star.U.H.loc (d.lift i) = P.star.U.H.loc u),
      (∀ j, P.coords (P.star.U.H.loc (γ j)) =
        eval₂Hom x.toRingHom (axis₀ (0 : τ → ℂ) (Puiseux.q (d.ray.z i + (j : ℂ))))) ∧
      ∀ k, Marking.remark h (w.b (d.lift i) k) = ∑ l, M l k • w.b u l := by
  sorry

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart.ZeroSection

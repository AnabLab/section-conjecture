import SectionConjecture.LogBound.PlaneAnchor.MarkedCollapse
import SectionConjecture.LogBound.PlaneAnchor.SweepRoute

/-!
# Radial data give collapse in the original markings
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.SectionFrame

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.NumberTheory.Transcendence.IteratedPeriods.Etale Smoothing.CollapseTower

open Filter CurveAnchor
open scoped unitInterval Topology

/-- The ambient family is proper. The slope, face and open, the marked
comparison and the radial data all use the same boundary edge. -/
theorem collapse_of_sweeps [Tangent.Current] [ArtinKit] [BettiMarkingLaws]
    {S J : Hall} {E : Tangent.Edge S.A J.A}
    {n c y : Type} [DecidableEq n] [Fintype n] [DecidableEq c] [Fintype c]
    (F : SectionFrame E n c y) (C₀ : Panel 2 S c) (D : ArithmeticSystem 2 J n)
    {Z : SchFT S.A} {V : SchFT J.A}
    {M : SchFT E.A} [IsProper M.π]
    (a : SFT.Cart (Sp.map E.base) Z M) (b : SFT.Cart (Sp.map E.loc) V M)
    (hV : CompatibleCohomology (Cell.single V))
    (m : Marking S c (Cell.single Z) 1) (d : Marking J n (Cell.single V) 1)
    (hm : m.DefinesArithmeticTransport C₀.toArithmeticSystem)
    (hd : d.DefinesArithmeticTransport D)
    (l : ∀ s, (Cell.single Z).Leg (S.port (S.loc s)))
    (k : ∀ s, (Cell.single V).Leg (J.port (J.loc ((F.ray s).lift 1))))
    (pinch : ∀ s, C(V.pt (J.seat (J.loc ((F.ray s).lift 1))), Z.pt (S.seat (S.loc s))))
    (matrix : ∀ s, Expresses (F.collapse s) (pullCell (pinch s) 1 ℚ ∘ m.b s)
      (d.b ((F.ray s).lift 1)))
    (H : ∀ s, ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r,
      Nonempty (Transport.RadialSweep a b (cut (F.ray s) r hr) r (F.ray s) (pinch s))) :
    F.CollapseLaw C₀ D := by
  let φ := Polynomial.eval₂RingHom (algebraMap ℚ E.A) E.t
  have : IsSFT (Sp.map φ) := by
    refine { toLocallyOfFiniteType := ?_ }
    let := φ.toAlgebra
    have : Algebra.Smooth (Polynomial ℚ) E.A := E.smooth
    exact HasRingHomProperty.Spec_iff.mpr (show φ.FiniteType from inferInstanceAs
      (Algebra.FiniteType (Polynomial ℚ) E.A))
  have : IsSFT (Sp.map (algebraMap ℚ (Polynomial ℚ))) :=
    (SFT.aff ℚ (Polynomial ℚ)).sft
  let q := Sp.map φ ≫ Sp.map (algebraMap ℚ (Polynomial ℚ))
  have : IsSFT q := by unfold q; infer_instance
  refine collapse_of_marks F C₀ D m d hm hd l k pinch matrix ?_
  intro s t r j x
  rw [hd.ready.transportTower_f, hm.ready.transportTower_f]
  exact Transport.sweep_route a b q F.ray hm.ready hV l k pinch H j s t r x

end SectionConjecture.LogBound.PlaneAnchor.SectionFrame

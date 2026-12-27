import SectionConjecture.LogBound.CurveAnchor.Through

/-! # Arithmetic comparison by the two analytic legs through the section -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open CurveAnchor

/-- The analytic legs need only compare a ray with the section ray over its
projected mark. The section quotient can be specified independently. -/
theorem ar_of_section [Current] {S D U : Hall} {E : Edge D.A U.A}
    (π : Pass D S) (ι : Pass S D)
    {n y : Type} [Fintype n] [DecidableEq n] [Fintype y] [DecidableEq y]
    (X : ArithmeticSystem 2 U n) (Y : Panel 2 S y)
    (β : ∀ s : D.Mark, MarkedRay U E (D.eval s) → Matrix y n ℚ)
    (w : ∀ u : S.Mark, MarkedRay U E (D.eval (ι.lift u)))
    (Q : S.Mark → Matrix y n ℚ)
    (mid : ∀ u v r, Agrees X (Y.pull π).toArithmeticSystem
      (w u) (w v) (Q u) (Q v) (ι.sendLift u v r))
    (left : ∀ s a p, Agrees X (Y.pull π).toArithmeticSystem
      a (w (π.lift s)) (β s a) (Q (π.lift s)) (D.sail p))
    (right : ∀ s a p, Agrees X (Y.pull π).toArithmeticSystem
      (w (π.lift s)) a (Q (π.lift s)) (β s a) (D.sail p))
    (s t : D.Mark) (a : MarkedRay U E (D.eval s)) (b : MarkedRay U E (D.eval t))
    (r : D.Route (D.loc s) (D.loc t)) :
    Agrees X (Y.pull π).toArithmeticSystem a b (β s a) (β t b) r := by
  rw [← Hom.id_send r]
  refine CurveAnchor.through X (Y.pull π).toArithmeticSystem (Hom.id D) (ι.comp π).toHom
    rfl rfl ((ι.comp π).loc_lift s).symm ((ι.comp π).loc_lift t).symm
    a b (w (π.lift s)) (w (π.lift t)) _ _ _ _ r (left s a) ?_ (right t b)
  change Agrees X (Y.pull π).toArithmeticSystem _ _ _ _ ((ι.comp π).sendLift s t r)
  rw [Pass.comp_sendLift]
  exact mid _ _ _

end SectionConjecture.LogBound.PlaneAnchor

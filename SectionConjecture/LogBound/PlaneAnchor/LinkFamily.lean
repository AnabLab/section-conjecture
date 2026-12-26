import SectionConjecture.LogBound.PlaneAnchor.SectionPaths
import SectionConjecture.LogBound.PlaneAnchor.PathLift

/-!
# One family of corrections for descent and for the link

The choice at an endpoint is made before the path is known. In particular
the rays on the section always inherit their corrections from the family
on the full face.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped Matrix.Norms.Elementwise

variable [Current] {S D W U : Hall} {n : Type} [DecidableEq n] [Fintype n]

/-- The regular Legendre marking stays fixed over the whole face. -/
structure Family (E : Edge D.A U.A) (X : Coeff U n) (L : Coeff U (Fin 2))
    (F : D.Mark → LinkFrame n) where
  M : ∀ s (a : MarkedRay U E (D.eval s)), (F s).Lift X L a
  V : GL (Fin 2) ℂ
  fixed : ∀ s, (F s).V = V
  paths : ∀ s t a b (p : Path (D.loc s) (D.loc t)), Nonempty (PathLift F (M s a) (M t b) p)

namespace Family

variable {E : Edge D.A U.A} {X : Coeff U n} {L : Coeff U (Fin 2)}
    {F : D.Mark → LinkFrame n} (A : Family E X L F)
    {E₀ : Edge S.A W.A} {ι : Pass S D} {k : Pass W U} (h : Strict E₀ E ι.toHom k)
    (a : ∀ s : S.Mark, MarkedRay W E₀ (S.loc s).toRingHom)

/-- The movement for arithmetic descent uses continuity of the rectangular
comparison along the section, before any target system is available. -/
theorem motion (law : SectionLaw n)
    (hc : Continuous (fun s => (F (ι.lift s)).value)) :
    SectionMotion h a (F := fun s => F (ι.lift s))
      (fun s => A.M (ι.lift s) (sectionRay h a s)) := by
  apply section_motion_of_paths
  · intro s t p
    obtain ⟨P⟩ := A.paths _ _ (sectionRay h a s) (sectionRay h a t) p
    exact ⟨_, P.plane, P.legendre⟩
  · intro s t γ
    let q := γ.map ι.lift.continuous
    obtain ⟨P⟩ := A.paths _ _ (sectionRay h a s) (sectionRay h a t) (q.map D.loc.continuous)
    exact ⟨_, P.plane, P.legendre, P.fixed law q (fun _ => rfl)
      (hc.comp γ.continuous) A.V A.fixed⟩

/-- Transport on any analytic leg, including one to a pushed section ray. -/
theorem analytic {Y : Panel 2 D n} (Z : Face Y F)
    (law : PathLaw Y (fun m => (F m).Q)) (hY : Continuous Y.P)
    (s t : D.Mark) (u : MarkedRay U E (D.eval s)) (v : MarkedRay U E (D.eval t))
    (p : Path.Homotopic.Quotient (D.loc s) (D.loc t)) :
    Agrees (block X L).toArithmeticSystem Y.toArithmeticSystem
      u v (A.M s u).project (A.M t v).project (D.sail p) := by
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨P⟩ := A.paths s t u v q
  exact P.agrees Z law hY A.V A.fixed

end Family
end SectionConjecture.LogBound.PlaneAnchor.LinkFrame

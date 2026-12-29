import SectionConjecture.LogBound.CurveAnchor.RayQuotient
import SectionConjecture.LogBound.CurveAnchor.Target
import SectionConjecture.LogBound.LegendreBlock.Logarithmic

/-!
# The Kummer link on a given edge

Use the coefficient of the two Legendre passes before the final
pullback. The choices of rational quotient are made once for each
marking and marked ray, independently of the arithmetic route.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily LegendreBlock Matrix KummerPanel

variable {S H J D U : Hall} {y : S.Aˣ} {z : C(S.Mark, ℂ)}
    (hz : ∀ s, Complex.exp (z s) = S.eval s y)
    (m : Model H.E) (f₁ f₂ : Pass J (line H.E).H) (f : Pass U J)

/-- The ordered tensor and dual give the conjugation action for
the periods, with the two passes composed all the way to the edge. -/
theorem periods (x : U.Mark) :
    ((hom m.L f₁ f₂).pull f).P x =
    action (m.X.P ((f₁.comp f).lift x)) (m.X.P ((f₂.comp f).lift x)) := by
  simp only [hom, Coeff.pull_P, Coeff.tensor_P, Coeff.dual_P, m.period]
  rfl

/-- The same action on the dyadic systems, including the image route. -/
theorem transports (x x' : U.Mark) (r : U.Route (U.loc x) (U.loc x')) :
    ((hom m.L f₁ f₂).pull f).tr x x' r =
    action ((m.X.toArithmeticSystem.pull (f₁.comp f)).tr x x' r)
      ((m.X.toArithmeticSystem.pull (f₂.comp f)).tr x x' r) := by
  rw [Coeff.pull_toArithmeticSystem, hom_system _ _ _ m.system]
  simp only [ArithmeticSystem.pull_tr, ArithmeticSystem.tensor_tr,
    ArithmeticSystem.dual_tr, Pass.comp_sendLift]
  rfl

theorem grades : ((hom m.L f₁ f₂).pull f).grade = homGrade := by
  simp only [hom, Coeff.pull_grade, Coeff.tensor_grade, Coeff.dual_grade, m.grade]
  rfl

variable [Current] {e : Edge D.A U.A}

include hz in
/-- A link for the actual Hom coefficient whenever the ratio of
the two multiplier units on the face is the prescribed unit. -/
theorem link (p : Pass H S) (g : Pass D H)
    (C : Coordinate e (f₁.comp f)) (C' : Coordinate e (f₂.comp f))
    (hu : e.base C'.u = e.base C.u * (p.comp g).ψ y) :
    Nonempty (Link e ((hom m.L f₁ f₂).pull f) (Hom.id D)
      (((kummerPanel hz).pull p).pull g)) := by
  obtain ⟨F⟩ := frame m.leg
  let q := p.comp g
  let v := Units.map q.ψ.toMonoidHom y
  let Q (s : D.Mark) (a : MarkedRay U e (D.loc s).toRingHom) :
      RayQuotient F C C' a (z (q.lift s)) :=
    Classical.choice (rayQuotient F C C' v hu a _ (exp_image hz q s))
  refine ⟨⟨deRham D.A, ?_, fun s a => (Q s a).β, fun s a => (Q s a).onto, ?_, ?_, ?_⟩⟩
  · intro s k
    rw [grades, deRham_eval]
    exact filtration (z (q.lift s)) k
  · intro s t a b r
    rw [target_tr, transports, Hom.id_send]
    exact (Q s a).ar (Q t b) g.le v hu (exp_image hz q s) (exp_image hz q t) r
  · intro s a
    simp only [periods, deRham_eval]
    exact (Q s a).cmp
  · intro s a R hr
    rw [transports] at hr
    exact (Q s a).turn R hr

end SectionConjecture.LogBound.CurveAnchor.Legendre

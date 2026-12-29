import SectionConjecture.LogBound.CurveAnchor.BaseChart
import SectionConjecture.LogBound.CurveAnchor.Mild
import SectionConjecture.LogBound.CurveAnchor.MappedEdge
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Transport
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.Existence
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.InductionTheorem

/-!
# An anchor for the Kummer panel

The condition on the unit is global. It supplies one fibre on which
the two Legendre pullbacks have separated singularities. The link
applies over every marked point, including specializations to one.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients LegendreFamily
open FlagGeneration.CurveDetection LegendreBlock LegendreTest

variable {S : Hall} {y : S.Aˣ} {z : C(S.Mark, ℂ)}
    (hz : ∀ s, Complex.exp (z s) = S.eval s y)

/-- The two Legendre pullbacks and the projection test on a principal
open of the original marked base. -/
theorem atProjection [Current] (hy : y ≠ 1) :
    ∃ (H : Hall) (p : Pass H S) (b : CurveInduction H)
      (f₁ f₂ : Pass b.star.U.H (line H.E).H) (m : Model H.E),
      p.toHom.Principal ∧
        AtProjection ((kummerPanel hz).pull p) b (hom m.L f₁ f₂) := by
  obtain ⟨H,p,c,b,f₁,f₂,m,hp,hc,_,maps,_,_,hr⟩ := anchor_data y hy
  refine ⟨H,p,b,f₁,f₂,m,hp,LegendreTest.projection _ m hc maps hr ?_⟩
  intro D U e f g a hf hg δ hδ hδ0 ht
  exact edge_link hz p m hc maps hf hg δ hδ hδ0 ht

attribute [local instance] Edge.current

/-- The Kummer panel of a unit different from one admits an anchor
after principal shrinking, over a field containing i. -/
theorem anchor (hy : y ≠ 1) (i : Complex.I ∈ S.E) :
    ∃ (H : Hall) (p : Pass H S), p.toHom.Principal ∧
      Anchor ((kummerPanel hz).pull p) := by
  let := Coefficients.inducing
  let := Jacobi.inductionAvailable
  obtain ⟨H,p,b,f₁,f₂,m,hp,h⟩ := atProjection hz hy
  exact ⟨H,p,hp,InductionAvailable.anchor _ _ _ (p.le i)
    ⟨0, fun s => kF_of_nonpos (w := z (p.lift s)) le_rfl⟩ b _ _ h⟩

end SectionConjecture.LogBound.KummerPanel

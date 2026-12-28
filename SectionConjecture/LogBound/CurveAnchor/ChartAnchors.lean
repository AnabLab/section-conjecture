import SectionConjecture.LogBound.CurveAnchor.FamilyAnchors

/-!
# Kummer anchors on a charted base, without shrinking

Trperiod 1097–1106 and 1145–1157. On a base which already has étale coordinates over its
constants, the algebraic data of the Kummer anchor exist on the base itself
(`LegendreTest.algebraic_data`). So every unit different from one has a continuous logarithm
whose Kummer panel has an anchor at the identity pass. This is `family_anchors` without the
principal shrinking, for a base that is charted before the plane fibre is taken.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open Jacobi Tangent Coefficients LegendreFamily LegendreBlock LegendreTest

attribute [local instance] Tangent.Edge.current

/-- **Kummer anchors on a charted base.** If the base `H` has étale coordinates `θ` over its
constants and contains `Complex.I`, then for any family of units different from one there are
continuous logarithms `z` on the marking space with anchors of the Kummer panels at the identity
pass. Trperiod 1097–1106 and 1145–1157. -/
theorem chart_anchors {H : Hall} {κ : Type} (y : κ → H.Aˣ) (hy : ∀ j, y j ≠ 1)
    (i : Complex.I ∈ H.E) {ι : Type} [Finite ι] {θ : ι → H.A} (hθ : Charted H.E θ) :
    ∃ (z : κ → C(H.Mark, ℂ)) (hz : ∀ j s, Complex.exp (z j s) = H.eval s (y j)),
      ∀ j, Anchor ((kummerPanel (hz j)).pull (Pass.id H)) := by
  have hne (j : κ) : H.eval H.zero (y j) ≠ 0 := ((y j).isUnit.map (H.eval H.zero)).ne_zero
  choose z _ hz using fun j =>
    exists_log (H := H) (y j) (Complex.log (H.eval H.zero (y j))) (Complex.exp_log (hne j))
  refine ⟨z, hz, fun k => ?_⟩
  let r := Pass.id H
  have hk : Units.map r.ψ.toMonoidHom (y k) ≠ 1 := fun h =>
    hy k (Units.ext (congrArg Units.val h))
  let := Coefficients.inducing
  let := Jacobi.inductionAvailable
  obtain ⟨c, b, f₁, f₂, m, hc, _, maps, _, _, rich⟩ := algebraic_data _ hθ hk
  have h : AtProjection ((kummerPanel (hz k)).pull r) b (hom m.L f₁ f₂) := by
    refine LegendreTest.projection _ m hc maps rich ?_
    intro D U e f g a hf hg δ hδ hδ0 ht
    exact edge_link (hz k) r m hc maps hf hg δ hδ hδ0 ht
  exact InductionAvailable.anchor _ _ _ (r.le i)
    ⟨0, fun s => kF_of_nonpos (w := z k (r.lift s)) le_rfl⟩ b _ _ h

end SectionConjecture.LogBound.KummerPanel

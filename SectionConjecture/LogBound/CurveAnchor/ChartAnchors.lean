import SectionConjecture.LogBound.CurveAnchor.FamilyAnchors

/-!
# Kummer anchors on a charted base, without shrinking

Trperiod 1097–1106 and 1145–1157. On a base which already has étale coordinates over its
constants, the algebraic data of the Kummer anchor exist on the base itself
(`LegendreTest.algebraic_data`). So every unit different from one has a continuous logarithm
whose Kummer panel has an anchor at the identity pass (`chart_anchors`), and more generally
along any pass to a charted base (`pass_anchors`), such as a principal open re-anchored at a
generic mark. This is `family_anchors` without the principal shrinking, for a base that is
charted before the plane fibre is taken.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open Jacobi Tangent Coefficients LegendreFamily LegendreBlock LegendreTest

attribute [local instance] Tangent.Edge.current

/-- **Kummer anchors along a pass to a charted base.** Let `p : Pass J H` be a pass to a base
`J` with étale coordinates `θ` over its constants, and let `H` contain `Complex.I`. Then for
any family of units of `H` whose images under `p` are different from one there are continuous
logarithms `z` on the marking space of `H` whose Kummer panels, pulled back along `p`, have
anchors. Trperiod 1097–1106 and 1145–1157. -/
theorem pass_anchors {H J : Hall} {κ : Type} (y : κ → H.Aˣ) (p : Pass J H)
    (hy : ∀ j, p.ψ (y j) ≠ 1) (i : Complex.I ∈ H.E) {ι : Type} [Finite ι] {θ : ι → J.A}
    (hθ : Charted J.E θ) :
    ∃ (z : κ → C(H.Mark, ℂ)) (hz : ∀ j s, Complex.exp (z j s) = H.eval s (y j)),
      ∀ j, Anchor ((kummerPanel (hz j)).pull p) := by
  have hne (j : κ) : H.eval H.zero (y j) ≠ 0 := ((y j).isUnit.map (H.eval H.zero)).ne_zero
  choose z _ hz using fun j =>
    exists_log (H := H) (y j) (Complex.log (H.eval H.zero (y j))) (Complex.exp_log (hne j))
  refine ⟨z, hz, fun k => ?_⟩
  have hk : Units.map p.ψ.toMonoidHom (y k) ≠ 1 := fun h =>
    hy k (congrArg Units.val h)
  let := Coefficients.inducing
  let := Jacobi.inductionAvailable
  obtain ⟨c, b, f₁, f₂, m, hc, _, maps, _, _, rich⟩ := algebraic_data _ hθ hk
  have h : AtProjection ((kummerPanel (hz k)).pull p) b (hom m.L f₁ f₂) := by
    refine LegendreTest.projection _ m hc maps rich ?_
    intro D U e f g a hf hg δ hδ hδ0 ht
    exact edge_link (hz k) p m hc maps hf hg δ hδ hδ0 ht
  exact InductionAvailable.anchor _ _ _ (p.le i)
    ⟨0, fun s => kF_of_nonpos (w := z k (p.lift s)) le_rfl⟩ b _ _ h

/-- **Kummer anchors on a charted base.** If the base `H` has étale coordinates `θ` over its
constants and contains `Complex.I`, then for any family of units different from one there are
continuous logarithms `z` on the marking space with anchors of the Kummer panels at the identity
pass. Trperiod 1097–1106 and 1145–1157. -/
theorem chart_anchors {H : Hall} {κ : Type} (y : κ → H.Aˣ) (hy : ∀ j, y j ≠ 1)
    (i : Complex.I ∈ H.E) {ι : Type} [Finite ι] {θ : ι → H.A} (hθ : Charted H.E θ) :
    ∃ (z : κ → C(H.Mark, ℂ)) (hz : ∀ j s, Complex.exp (z j s) = H.eval s (y j)),
      ∀ j, Anchor ((kummerPanel (hz j)).pull (Pass.id H)) :=
  pass_anchors y (Pass.id H) (fun j h => hy j (Units.ext h)) i hθ

end SectionConjecture.LogBound.KummerPanel

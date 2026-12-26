import SectionConjecture.LogBound.SeedCategory.Fixed
import SectionConjecture.LogBound.SeedCategory.Recorded

/-!
# The tangent family of the fixed root

The grading and comparison are those of the original root. On a plot
through the base point, the unique choice of tempo evaluates the root
connection in exactly the direction of the plot.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Period Availability Nonstandard Transport

private lemma root_tangent (X : SystemData) (hx : X.X.Good)
    (j : EmbeddingReturn X.X.H) (t : Plot X.X.H) :
    panelTangent X.X.V X.X.grade X.X.weight j t =
      atTangent X (t.pt 0) j (sight t ∘ X.X.coord) := by
  unfold panelTangent atTangent
  rw [hx.gives]
  rfl

/-- The comparison of the fixed panel records the root in the same tests. -/
theorem root_agrees (X : SystemData) (hx : X.X.Good) :
    ∀ᵂ M, ∀ {S : Scale} (g : JumpContext S ☆X) (t : Test S ☆X), Through g.x t →
      Agrees (panelFamily (I := Ix.E ☆X.X.n) g t (fixedPanel X X.X.V)
        ✧(X.X.grade) ✧(X.X.weight)) g.root := by
  eventually M =>
  intro S g t h
  constructor
  · transfer
    rfl
  · intro p D
    have e := (h D).1
    have v := ‡tempo_unique (h D).2 (g.tempo D)
    unfold panelFamily fixedPanel
    transfer +merge [e, v]
    rw [← e, ← v]
    exact heq_of_eq (root_tangent X hx ..)

end SectionConjecture.LogBound.SeedCategory

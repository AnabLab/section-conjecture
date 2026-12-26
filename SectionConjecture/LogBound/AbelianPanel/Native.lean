import SectionConjecture.LogBound.AbelianPanel.BoundaryMap
import SectionConjecture.LogBound.AbelianPanel.Level
import SectionConjecture.LogBound.AbelianPanel.PointTransport
import SectionConjecture.LogBound.SeedBridge

/-!
# The seed bridge in the prescribed abelian frame

Keep the point subobject and the comparison in the adapted bases after
pullback. Direct application of the bridge below takes a degeneration
witness for this panel. The application through a larger anchored panel
uses the maps of the compatible diagram instead.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems Cell Module Groups
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization Jacobi.PeriodGeneration

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {E : G.VecExt}
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {L : C(H.Mark, E.total.Lie (base H))} (A : Standard E Z a L)

/-- The unit line of the abelian generator after arbitrary pullback. -/
theorem Standard.unit_on (h : G.AbVar) {J : Hall} (f : Pass J H) :
    ∃ u : (Panel.tate 2 J 0).Map (A.F.P.pull f), u.Mono := by
  obtain ⟨u, _, hu⟩ := A.F.boundary_inclusion h
    (unit_arithmetic (m := pointMark H) (pointMark_apply H) (compatible_point H))
  have he : (Panel.tate 2 H 0).pull f = Panel.tate 2 J 0 := by
    simp only [Panel.tate, Panel.pull_powers]
  rw [← he]
  exact ⟨u.pull f, (Panel.Map.pull_mono u f).2 hu⟩

/-- A direct anchor on the pulled abelian panel gives a native realization
after a single further localization, in the same marked logarithmic frame. -/
theorem Standard.native_of_anchor [Tangent.Current] (h : G.AbVar) {J : Hall} (f : Pass J H)
    (four : Period.LevelFour (A.F.P.pull f).toArithmeticSystem)
    (ha : CurveDetection.Anchor (A.F.P.pull f)) :
    ∃ d : J.A, d ≠ 0 ∧ ∀ (K : Hall) (g : Pass K J), IsUnit (g.ψ d) →
      ∃ i, ∃ b : Box (n := FI.of (Unit ⊕ ι)) i (A.F.P.pull (f.comp g)),
        b.X.Good ∧ DegreeEstimates.Native RealizableData b.X := by
  obtain ⟨u, hu⟩ := A.unit_on h f
  obtain ⟨d, hd, hs⟩ := SeedBridge.native_of_panel (n := FI.of (Unit ⊕ ι)) (A.F.P.pull f)
    (A.F.sound.pull f) (Coefficients.Moderate.pull A.regular f) four
    relativeWeight (relativeGrade A.support)
    (fun s => A.weight (f.lift s)) (fun s => A.filtration (f.lift s)) u hu ha
  exact ⟨d, hd, fun K g hg => by rw [Panel.pull_comp]; exact hs K g hg⟩

end SectionConjecture.LogBound.AbelianPanel

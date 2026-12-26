import SectionConjecture.Ported.OAI.Lifts
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Generation
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Construction
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FirstPeriods
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MovingCusp
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CleanExistence
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreExistence
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.PeriodSystem
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback

/-!
# From anchors to pinned realizations (the bridge of `lem:gen` (b), #2721)

OAI's curve detection turns an anchor of a period panel (after shrinking) into a detector family,
detector families give geometric packets (`DetectorFamily.hasDetectors`), and packets give formal
detection (`lifts`), hence `RealizableData` (`criterion_of`). `RealizableData` provides, at every
scale, a `PinnedRealization` of the comparison of the system with its connection. That is the
input of `PinnedRealization.cr`, which yields the flag (14.4) as a specialization once `V ⊕ D` is
presented from the generators (`E∨` and the Kummer panels of the coordinates).

* `generation_realizable`: the generation criterion for `Native RealizableData`.
* `generation_realizable_of_rules`: the same with OAI's proved rules discharged.
* `native_of_panel`: for one panel. A sound panel with moderate periods, dyadic level four,
  standard weight and Hodge shapes, a unit injection and an anchor carries, after shrinking, a good
  system (OAI's `wrap`) satisfying `RealizableData`. This is what each generator of `V ⊕ D` needs.
-/

namespace SectionConjecture.LogBound.SeedBridge

open OAI.AlgebraicGeometry.ZilberPink
open FlagGeneration FlagRealization

variable [Tangent.Current]

/-- Anchored good systems with a unit injection satisfy `RealizableData` after shrinking (and
also with a Tate coordinate added, given a Tate injection into the endomorphisms). -/
theorem generation_realizable [HodgeMetric.Rules] [CurveDetection.CurveCriterion] :
    CurveDetection.GenerationCriterion (DegreeEstimates.Native RealizableData) :=
  GeometricDetection.generationCriterion RealizableData (criterion_of Ported.OAI.lifts)

/-- `generation_realizable` with OAI's proved rules: only the tangent structure remains, which
`Tangent.Edge.current` provides. -/
theorem generation_realizable_of_rules :
    CurveDetection.GenerationCriterion (DegreeEstimates.Native RealizableData) := by
  have : HodgeMetric.Rules := HodgeMetric.rules
  have : LineCohomology.Rules := LineCohomology.rules
  have : CurveDetection.CurveCriterion :=
    CurveDetection.curveCriterion Coefficients.exists_clean Coefficients.exists_legendre
  exact generation_realizable

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FlagInterpolation in
open Jacobi.PeriodGeneration in
/-- **One generator.** A sound panel with moderate periods, dyadic level four, standard weight and
Hodge shapes, a unit injection and an anchor: after shrinking (inverting some `d₀ ≠ 0`), every
pullback carries a good system (OAI's `wrap`) that satisfies `RealizableData`. -/
theorem native_of_panel {H : Hall} {n : Groups.FI} (V : Panel 2 H n) (hv : V.Sound)
    (hp : Coefficients.Moderate V.P) (four : Period.LevelFour V.toArithmeticSystem) (w d : n → ℤ)
    (W : ∀ s p, (V.fiber s).W p = std (-w) (-p))
    (F : ∀ s, (V.fiber s).F = push (V.P s).val (std d))
    (u : (Panel.tate 2 H 0).Map V) (hu : u.Mono) (a : CurveDetection.Anchor V) :
    ∃ d₀ : H.A, d₀ ≠ 0 ∧ ∀ (S' : Hall) (g : Pass S' H), IsUnit (g.ψ d₀) →
      ∃ (i : Groups.FI) (b : Box i (V.pull g)), b.X.Good ∧
        DegreeEstimates.Native RealizableData b.X := by
  obtain ⟨D, hD₁, hD₂⟩ := generation_realizable_of_rules
  obtain ⟨d₀, hd, hg⟩ := hD₁ H n V a
  refine ⟨d₀, hd, fun S' g hg' => ?_⟩
  obtain ⟨i, b, hb⟩ := wrap (V.pull g) (hv.pull g) (hp.pull g) (four.pull g) w d
    (fun s p => W (g.lift s) p) (fun s => F (g.lift s))
  have e : (Panel.tate 2 H 0).pull g = Panel.tate 2 S' 0 := by
    simp only [Panel.tate, Panel.pull_powers]
  have hm : ∃ u' : ((Panel.tate 2 H 0).pull g).Map (V.pull g), u'.Mono :=
    ⟨u.pull g, (Panel.Map.pull_mono u g).2 hu⟩
  rw [e] at hm
  obtain ⟨u', hu'⟩ := hm
  exact ⟨i, b, hb, (hD₂ i b.X (hg S' g hg') hb u' hu').1⟩

end SectionConjecture.LogBound.SeedBridge

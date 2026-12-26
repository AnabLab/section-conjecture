import SectionConjecture.Ported.OAI.Lifts
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Generation
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Construction
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FirstPeriods
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MovingCusp
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CleanExistence
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreExistence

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

end SectionConjecture.LogBound.SeedBridge

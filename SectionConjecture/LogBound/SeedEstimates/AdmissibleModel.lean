import SectionConjecture.LogBound.SeedEstimates.LivePlan
import SectionConjecture.LogBound.SeedEstimates.OrdinaryImages
import SectionConjecture.LogBound.SeedEstimates.OrdinaryModel
import SectionConjecture.LogBound.SeedEstimates.AdmissibleInputs

/-!
# The forcing category for the selected detector rays

For #2721, trperiod 1129–1157. The six rules all refer to the same
admissible pairs and the same directed family of ordinary refinements.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    [IsDirectedOrder (Subtype P)] (d : Subtype P) (A : RaySelection P)

/-- Closure of the admissible Laurent plans under all forcing rules. -/
theorem admissible.laws : LaurentLaws (admissible d A) d where
  unit := Realizes.unit d (admissible.unit d A)
  plus l r := Realizes.plus l (admissible.stable d A) r
  map f onto h := Realizes.map h (admissible.stable d A) f onto
  comap f inj h := Realizes.comap h (admissible.stable d A) f inj
  tensor := Realizes.tensor (admissible.stable d A)
    (fun _ _ h => admissible.good h) (fun _ _ _ h k => admissible.tensor h k)
  dual := Realizes.dual (fun _ _ h => admissible.dual h)

/-- The chosen ordinary category, indexed by the actual ray selection. -/
def admissible.model : Model (admissible d A) :=
  Ordinary.model d (admissible.laws d A)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

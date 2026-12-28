import SectionConjecture.LogBound.SeedEstimates.PairedBells
import OAI.AlgebraicGeometry.ZilberPink.Transport.CombinedSeeds

/-!
# Integrality of the diagonal system of a detector

Trmark 155–220. The system on the generating line of a paired detector is the
tensor of the two pulled-back systems, the second dualized
(`GeneratingLine.Diagonal.system`). It is integral as soon as the period variation is
good, since pullback, dual and tensor preserve integrality. This is the frame
system of each seed in the seed producer of doubt 13 (#3672), where
`SeedFrames.ofIntegral` needs it for `Diagonal.system r.Y.V left right`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.Diagonal

open OAI.AlgebraicGeometry.ZilberPink Transport HodgeMetric
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
    {n : Type} [DecidableEq n] [Fintype n] {H : Hall}

/-- The diagonal system of a good period variation along any two passes is integral. -/
theorem system_integral {V : PeriodVariation B n} (hV : V.Good) (f g : Pass H B.U) :
    (system V f g).Integral :=
  Tool.tensor.integral (hV.integral.pull f) ((Tool.dual.integral hV.integral hV.integral).pull g)

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.Diagonal

import SectionConjecture.LogBound.SeedEstimates.PlacedGrade

/-!
# The measured input in two lifts of the same finite frame

Basischange 70–105 and trwindow 92–116. On the given grid, a seat
reads a placed flag only through the change reduced on its band.
The integral markers themselves may differ.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Matrix HodgeState Schanuel Circuit
open scoped Grid Alphabet

/-- As in basischange, lines 70–105, and trwindow, lines 92–116, the reading
on a fixed band depends only on the finite change of frame. -/
theorem placed_recenter {I : Type} [DecidableEq I] [Fintype I] {k : ℝ}
    {a : ThermalData k} {t : Therm} (W : GridW a t) (K : Region)
    {d e : GL I ℤ_[2]} (h : reduceP K d = reduceP K e) (z : Smooth I) :
    recenter (placed d z) W K = recenter (placed e z) W K := by
  have same : renameP K d = renameP K e := congrArg (DigitWindows.ccontraAdd _) h
  apply run_injective ((renameP K d).trans (AddEquiv.refl _)).toEquiv
  rw [placed_emit, same, placed_emit]

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

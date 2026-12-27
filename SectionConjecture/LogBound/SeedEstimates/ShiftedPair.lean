module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.ResidueLine
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Logarithms
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Specialization
public import Mathlib.RingTheory.Nilpotent.Exp
import all OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.LogGraph

/-!
# The two residue lines after extension to Laurent series

For trperiod 1129–1155, #2721 and #3672. Use the computation in OAI
FormalDetection/LogGraph with the two jumps given over the ordinary
coefficient field before translating the first tensor factor.
-/

public section

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector.Tate

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration ResidueLines
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems.FormalFlags
open Matrix IsNilpotent
open scoped LaurentSeries PowerSeries

/-- Laurent scalar extension of the two jumps and translation by the residue. -/
theorem shiftedPair {K : Type} [Field K] [CharZero K]
    {I : Type} [DecidableEq I] [Fintype I] {F : ModuleFlag K I}
    {C : Matrix I I K} {n : ℕ} (z : C ^ (n+1+1) = 0)
    (e : (F.tensor (dualF F)).comap (pair C n) =
      (ModuleFlag.jump (-(n : ℤ))).plus (ModuleFlag.jump (-(n+1))))
    (t : K⟦X⟧) :
    let L := F.vecScale (algebraMap K K⸨X⸩)
    ((L.map (exp ((t : K⸨X⸩) • castL C))).tensor (dualF L)).comap (castL (pair C n)) =
      (ModuleFlag.graph t).shift (-(n+1)) := by
  dsimp only
  rw [castL, pair_map]
  apply residuePair_graph
  · rw [← Matrix.map_pow, z, Matrix.map_zero _ (map_zero _)]
  · rw [← scale_dual, ← scale_tensor, ← pair_map, ← ModuleFlag.scale_comap,
      e, ModuleFlag.scale_plus, scale_jump, scale_jump]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector.Tate

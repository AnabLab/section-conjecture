import OAI.AlgebraicGeometry.ZilberPink.Availability.ComparisonMaps
import OAI.AlgebraicGeometry.ZilberPink.Availability.InternalFiltration
import OAI.AlgebraicGeometry.ZilberPink.Availability.TensorGrading
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MovingCusp

/-!
# The grading at the actual displaced return

Use the fibre of the return itself, including for the second, dual leg.
Only the good estimate of the certificate enters the bound.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Transport
open FlagInterpolation

variable [Tangent.Current]

local instance : HodgeMetric.Rules := HodgeMetric.rules

/-- The fibre argument of OAI's `EstimateFamily.Cert.casts` at any mark. -/
theorem displaced_casts : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {i : Ix} [Finite i.E]
    {X : EstimateFamily i} {S d x j}, X.Cert S d x j → ∀ p : X.Mark,
    let H := X.fork p
    Casts H d ∧ quiescent H = X.flag p := by
  eventually M =>
  intro _ _ i _ X S d x j cert p H
  unfold H
  have good := cert.good
  obtain ⟨cast, read⟩ := ‡casts_mhs i.E (X.fiber p) d (by
    transfer [good]
    exact (X.c.fiber_fits good.periodVariation _).mono good.L_le)
  refine ⟨cast, read.trans ?_⟩
  apply congrArg (asFlt ℂ _)
  transfer
  rfl

/-- In the two legs use the same grading and the same arrival flag. -/
theorem displaced_pair_casts : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {i : Ix} [Finite i.E]
    {X : EstimateFamily i} {S d x j}, X.Cert S d x j → ∀ p : X.Mark,
    let H := X.fork p
    let F := X.flag p
    Casts (glTens (H, glDual H)) (d + d) ∧
      quiescent (glTens (H, glDual H)) = F.tensor (dualF F) := by
  eventually M =>
  intro _ _ i _ X S d x j cert p H F
  unfold H F
  obtain ⟨cast, read⟩ := ‡displaced_casts cert p
  refine ⟨cast.tensor cast.dual, ?_⟩
  rw [cast.read_tensor cast.dual, cast.read_dual, read]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

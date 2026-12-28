import OAI.AlgebraicGeometry.ZilberPink.Availability.GaugeCost
import OAI.AlgebraicGeometry.ZilberPink.Availability.InternalNorm
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DeligneEstimate
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MovingCusp
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.OrbitApproximation

/-!
# Polynomial bounds on the grading at a displaced mark

Use the Deligne estimate at the fibre itself. The depth of the ready chart
and the price of the certificate are limited, so their product is below the
working height.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration.GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Transport HodgeMetric
open scoped Matrix.Norms.Elementwise

variable [Tangent.Current]

local instance : HodgeMetric.Rules := HodgeMetric.rules

/-- The argument of OAI's `EstimateFamily.Cert.H` in `Availability/GaugeCost`
at an arbitrary ready mark of limited depth. -/
theorem displaced_fork_bound (nearOrbit : DeligneBound) :
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {S : Transport.Scale} [Giant S.k] {d x j},
      X.Cert S d x j → ∀ (y : X.Mark) {v : ★ℝ}, Limited v → ☆(X.Ready y v) →
      Both (Poly S.k) (X.fork y) := by
  eventually M =>
  intro _ _ i _ X S hk d x j cert y v limited ready
  have := ‡indexWorld
  have le : X.price * v ≤ S.k :=
    (((‡EstimateFamily.Cert.price cert).mul limited).lt hk.huge).le
  have cd := (i.finite_iff.mp inferInstance).max (standard_natCast d)
  have bound := ‡nearOrbit i _ (X.fiber y) S.k cd hk.huge (by
    have good := cert.good
    transfer [good, ready, le]
    obtain ⟨-, inv, pol⟩ := (max_le_iff.trans (and_congr_right' max_le_iff)).mp ready.room
    exact good.cuspEstimate.nearOrbit good.periodVariation (le_max_left ..)
      (good.w_le.trans (le_max_right ..)) (good.L_le.trans (le_max_right ..))
      (good.K_le.trans (le_max_right ..)) _ _ good.adapts good.withinBound _ ready.mem
      v ready.one_le ready.bulk ready.unit inv pol le)
  apply ‡(asGL_bound ℂ) readsComplex bound
  transfer
  exact le_rfl

/-- Both directions of the paired grading at the same displaced mark. -/
theorem displaced_pair_bound :
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {S : Transport.Scale} [Giant S.k] {d x j},
      X.Cert S d x j → ∀ (y : X.Mark) {v : ★ℝ}, Limited v → ☆(X.Ready y v) →
      Both (Poly S.k) (glTens (X.fork y, glDual (X.fork y))) := by
  eventually M =>
  intro _ _ i _ X S _ d x j cert y v limited ready
  have b := ‡(displaced_fork_bound HodgeMetric.settled) cert y limited ready
  exact b.tens b.dual

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

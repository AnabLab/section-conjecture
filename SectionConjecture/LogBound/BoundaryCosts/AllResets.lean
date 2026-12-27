import SectionConjecture.LogBound.BoundaryCosts.PostPreparation
import SectionConjecture.LogBound.BoundaryCosts.LinkedTargets

/-!
# One cast event for all moving reindexings

The layer is fixed. Its output alphabet is finite even when its size
grows with the height. The scalar reading is unchanged, and the original
moving centre is transported by the same permutation as the pattern.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

local instance allResetsInterpolationSystem : InterpolationSystem := recovery.sky

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
  {k η J ε G : ℝ} {M : ℕ}

variable [OriginalSpaceLaws] [Arena.Facts] {e : ℝ}
  {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  (a : ThermalSamples.Sample k U τ T) [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]

open JointPlan JointPlan.Centres Grid

namespace Paired

variable {a} {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
  (v : Paired a ι I w η J ε e G M)

open SurfaceEnergy.JetCost ProductDisks

/-- The displacement allowance is paid before any change of output
coordinates. The comparison point and the disk use the same map. -/
theorem centre_after {δ κ : ℝ} (target : a.c.fuel.A v.moving.Y)
    (close : dist (v.y 0) target ≤ κ * Real.sqrt (Real.log k))
    (cost : κ ≤ δ / 512 * ScaleCap.width) (r : AddAut v.moving.Y) :
    dist ((v.post r).y 0) (run r.toEquiv target) ≤
      δ / 512 * (ScaleCap.width * Real.sqrt (Real.log k)) := by
  refine (dist_run r.toEquiv (v.y 0) target).trans_le ?_
  rw [← mul_assoc]
  exact close.trans (mul_le_mul_of_nonneg_right cost (Real.sqrt_nonneg _))

/-- The extra condition for a single cast. The fixed estimate is shared,
including by any later choice of the final moving coordinates. -/
def AllResets (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (b : (fest I (melodies k η)).Cast) : Prop :=
  let s := v.seed he inner
  Excess (hue Bool)
    (fun θ => dist (Aface s.ℓ' s.σ' s.g' s.d' s.q' s.J' s.t' I b.n θ)
      ((fest I s.M').target s.d' s.J' b s.y') / uMac k b.n) 0 ε ∧
  ∀ r : AddAut v.moving.Y, Nonempty (((v.post r).seed he inner).Disk b)

/-- Take the finite intersection at a single height, before the cast is
chosen. This also covers repeated and subsequently discarded markings. -/
theorem all_resets (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β)) :
    ∀ᶠ b in I.season.L, v.AllResets he inner b := by
  unfold AllResets
  let s := v.seed he inner
  refine Filter.Eventually.and s.fixed ?_
  apply Filter.eventually_all.mpr
  intro r
  exact ((v.post r).seed he inner).moving

end Paired
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice

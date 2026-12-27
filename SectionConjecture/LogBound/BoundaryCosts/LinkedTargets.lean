import SectionConjecture.LogBound.BoundaryCosts.LinkTargets
import SectionConjecture.LogBound.BoundaryCosts.SliceAssembly

/-!
# A link on the same pair of moving and scalar preparations

Trcal 114–189. The centre of the moving disk used for calibration is
the centre compared to the moving band. The scalar on the private input
stays at the initial point. Only the final scalar undergoes transport.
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

local instance : InterpolationSystem := recovery.sky

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
  {k η J ε G : ℝ} {M : ℕ}

variable [OriginalSpaceLaws] [Arena.Facts] {e : ℝ}
  {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  (a : ThermalSamples.Sample k U τ T) [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]

namespace Paired

open JointPlan SurfaceEnergy.JetCost Grid

variable {a} {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
  (v : Paired a ι I w η J ε e G M)
  (he : 0 < ε)
  (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
  {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]
  {δ : ℝ} {x : a.c.fuel.A Z}
  (z : ProbeProducts.Targets a.c.fuel.A Z v.moving.Y v.scalar.Y)

local notation "err" => δ / 512 * (ScaleCap.width * Real.sqrt (Real.log k))

/-- No change of sector or of centre after the disk is chosen. -/
def linkAt (hm : v.moving.temp.width ≤ ScaleCap.width)
    (hs : v.scalar.temp.width ≤ ScaleCap.width)
    (move : dist (v.y 0) z.moving ≤ err)
    (product : dist z.product x ≤ err) : Link (v.seed he inner) x δ :=
  Link.of_targets (s := v.seed he inner) z v.move.pos v.geom hm v.cap hs move product

/-- If Taylor supplies a nearby endpoint, retain that point, its
original cap and the same scalar program on the disk. -/
def linkEndpoint (y : a.c.fuel.A v.scalar.Y)
    (hm : v.moving.temp.width ≤ ScaleCap.width) (hs : v.scalar.temp.width ≤ ScaleCap.width)
    (cap : Arena.Caps 0 ScaleCap.width y)
    (move : dist (v.y 0) z.moving ≤ err)
    (endpoint : dist y z.scalar ≤ err)
    (product : dist z.product x ≤ err) : Link (v.seed he inner) x δ :=
  Link.of_endpoint (s := v.seed he inner) z y v.move.pos v.geom hm v.cap hs cap move endpoint product

end Paired
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice

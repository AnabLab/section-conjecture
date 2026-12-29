import SectionConjecture.LogBound.BoundaryCosts.Paired
import SectionConjecture.LogBound.LeafGates.Cloud

/-!
# Ratings on the moving side of an issued pair

Pojoin 19–37, trcal 114–189. Use the same thermal data as the
calibration and the very same wire gates installed by the program.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafGates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

open SeedEstimates

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} (v : Paired a I w η J ε e)
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))

/-- The per-tag estimate is a consequence of the calibration data. -/
theorem rates (n : ℕ) :
    Rates ((fest I (melodies k η)).K n) a.c.pod (v.seed he inner).ℓ
      (v.seed he inner).σ ((v.seed he inner).g n) := by
  intro j
  exact ⟨_, (v.moving.mesh.signalAt (retained a) v.move.field j).rates n⟩

end
end SectionConjecture.LogBound.LeafGates

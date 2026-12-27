import SectionConjecture.LogBound.LeafGates.MovingLeaves

/-!
# Common bounds for the shots of both menus

Trwindow 209–221. Retain the calibrated cost of each slice before
choosing any thermal page or phase. Both bounds hold with coefficient
one on the original macro scale.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Paired

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

open LeafGates

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {H : ℝ} {M : ℕ} (v : ArchSlice.Paired a ι I w η J ε e H M)

omit [Arena.Facts] in
/-- Uniform macro bound for the actual through-cloud moving gates. -/
theorem moving_sturdy (n : ℕ) (j : B × Fin v.moving.N) :
    ∀ᶠ i in a.c.pod.b.U, v.moving.ℓ.Sturdy (RingHom.id ℂ) (a.c.pod.b.t i)
      (uMac k n) (v.move.gates n j i) := by
  let p := v.move.price
  have hr := (v.moving.r j).rates_of_room (retained a) (p.room j) p.large v.move.paid.pos
    p.nonneg (p.pay j)
  have h := (signal_at v.moving.r (v.moving.slices p v.move.restrict) (retained a) j
    ((v.moving.r j).wet_of_room (p.room j)) hr).rates n
  have h₁ :=
    (v.moving.budget.calibration (Real.sqrt_le_iff.mp v.moving.amplitude).1).choose_spec.2.1
  have hc : Wire.charge H η ≤ 1 :=
    (p.charge η v.move.paid.pos).trans ((v.move.paid.cost.trans (min_le_left ..)).trans h₁)
  filter_upwards [h] with i hi
  exact hi.mono (a.c.pod.W.t_pos i)
    (mul_le_of_le_one_left (uMac_pos (one_lt_two.trans_le a.c.large) n).le hc)

omit [Arena.Facts] in
/-- The scalar calibration gives the same bound at the very same scale. -/
theorem scalar_sturdy (n : ℕ) (j : v.scalar.B × Fin v.scalar.N) :
    ∀ᶠ i in a.c.pod.b.U, v.scalar.ℓ.Sturdy v.scalar.place (a.c.pod.b.t i)
      (uMac k n) (v.scalar.gates n j i) := by
  have hc := (v.fixed.cost.trans (min_le_left ..)).trans v.fixed.unit
  filter_upwards [(v.scalar.mesh.signalAt (retained a) v.fixed.field j).rates n] with i hi
  exact hi.mono (a.c.pod.W.t_pos i)
    (mul_le_of_le_one_left (uMac_pos (one_lt_two.trans_le a.c.large) n).le hc)

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Paired

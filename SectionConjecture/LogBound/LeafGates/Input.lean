import SectionConjecture.LogBound.LeafGates.Sample

/-!
# The common pre-gate points on every sampling tray

Trmean 37–109. For the moving leaves the seed is already a finite
hall expression. Padding with origins puts its exact pre-gate point
on any prescribed tray. A perturbation of this representative has
precisely the same distance in the sampled chart.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafGates

noncomputable section

open Filter Topology OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts
open HodgeBounds
open scoped Alphabet

local instance : InterpolationSystem := recovery.sky
open LeafPlacement Groups Matrix
open scoped Kronecker
open BoundaryCosts.Physical PriceBounds Schanuel.ThermalPrice FinitePanels

variable [Digit] [OriginalSpaceLaws] {k ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {M : ℕ → Reg ℕ}
    {s : Seeds I M w ε} {n r : ℕ} (p : SamplingData (a := a) s e)
    (v : WindowCalendar w k e) {b : (fest I M).Cast} (hb : b.n = r + 3) (φ : Phases n)
    {W : Rope Unit Unit} (h : layout s.d.meal = W) (z : UnitAddTorus (Fin n))

local notation "mark" => SamplingData.sample p v r b hb φ

/-- The exact representative with unused slots at the origin. -/
def input (t : (mark).v.s.Tray) (l : Slot W) :
    Hall (mark).v.F.C ((mark).v.X ◇ t.reg) :=
  before ((fest I M).K b.n) a.c.fuel.C (atSlot s.d.meal h l) ⊠ hallO (mark).v.F.C t.reg

/-- The pre-gate point lies on every tray of the sampled stock. -/
theorem place_input (t : (mark).v.s.Tray) (l : Slot W) :
    (mark).v.s.place t (input p v hb φ h t l) = start (mark) h l :=
  Whole.place_pack_o (mark).v.F.C (mark).v.r.l t
    (before ((fest I M).K b.n) a.c.fuel.C (atSlot s.d.meal h l))

/-- Compute the pre-gate approximation error entirely on the finite tray. -/
theorem dist_input (t : (mark).v.s.Tray) (l : Slot W)
    (x : Hall (mark).v.F.C ((mark).v.X ◇ t.reg)) :
    dist ((mark).v.s.place t x) (start (mark) h l) = dist x (input p v hb φ h t l) := by
  rw [← place_input p v hb φ h t]
  exact (Whole.iso_place (mark).v.F.C (mark).v.r.l t).dist_eq _ _

end
end SectionConjecture.LogBound.LeafGates

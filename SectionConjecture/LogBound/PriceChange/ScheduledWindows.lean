import SectionConjecture.LogBound.PriceChange.BatchWindows
import SectionConjecture.LogBound.PriceChange.ScheduledBanks

/-!
# Signed windows from a scheduled terminal action

Trmean 190–222. After the replica, depth estimates and rounding
have been chosen, the comparison still uses the original single-step
readings at the prescribed phase point.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance scheduledGridSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance scheduledGridRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] [Nonempty Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    {v : MarkedArray a ι w η J α e G M entry} {i : Request h d × Test}
    {r n N : ℕ} {X : Γ → ℝ} {β ξ : ℝ}

open Plant.Readings (count count_pos)
open WindowErrors Volume OperandTests
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

open CostedLists PriceRows MarkedCatalogue Puiseux FullRows OperandSheets Groups

open LeafGates ArchOutput SignedSamples RowLaws InternalSheets

variable {c : Parameters} (s : Installation v i r c.privateDim N X β ξ)
    {Y K : Type} [Fintype Y] [Field K] [NumberField K] {o : ℕ}

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N')
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)


variable {ρ : Type} (l : ℕ) (x : PriceRows.Arch c (τ l) ρ)
    {M₀ δ y : ℝ} {E : Envelope}
    (b : ChartRoute v i Y K (c.ordinary + c.privateDim))
    (d₀ : ∀ j, s.Scheduled l j K b.p)
    (last : GrowthBudget K b.p)
    (paid : (s.chartBanks b l (s.scheduledUnits d₀) perm last).Fits a.c.large (τ l) r
      (M₀ + δ / (units a.c.large (τ l) r).R) E)
    (p₀ : ℕ) [Fact p₀.Prime] (hδ : 0 < δ) (C₁ C₂ : ℝ) (hy : |y| ≤ M₀)

local notation "F₀" => gridRows (c := c) (paid.price false) p₀ hδ C₁ C₂ hy true

set_option maxHeartbeats 400000 in
/-- Both signs and both orders at every arithmetic position, using
the step readings once at each of the markings. -/
theorem scheduled_windows (reads : s.ChartReadsAt b l)
    (hp : T l = (palette (F₀) x).1.2)
    (hx : x.2 = s.z) (hslot : s.AtChartSlots b x.1.1.2 x.1.2.1)
    (steps : ∀ j, (d₀ j).Reads (b.port x.1.2.1 s.z x.1.1.2)) :
    ∀ f, s.chart_observations perm hn he l x b (s.scheduledUnits d₀) last paid p₀ hδ C₁ C₂ hy f := by
  have eq := s.chart_issued b perm l x (s.scheduledUnits d₀) last paid p₀ hδ C₁ C₂ hy true
  rw [hx] at eq
  have atPort (j) := (s.scheduled_at d₀ j (steps j)).2
  intro f
  refine s.chart_windows perm hn he l x b (s.scheduledUnits d₀) last paid p₀ hδ C₁ C₂ hy f
    reads hp hx hslot ?_ ?_
  · rw [eq]
    exact fun j => (atPort j).1
  · rw [eq]
    exact fun j => (atPort j).2

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

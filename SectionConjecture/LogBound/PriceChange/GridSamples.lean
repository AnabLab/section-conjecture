import SectionConjecture.LogBound.PriceChange.GridSource
import SectionConjecture.LogBound.PriceChange.ChartObs

/-!
# Signed chart observations on the original cloud

Trmean 190–222 and trchoice 371–425. At the cloud index use the
actual grid bank and its two orders. The program comes from the
paid source at its arithmetic permutation, with the original signal.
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

local instance cloudSampleSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance cloudRecentering : GlobalRecentering := GlobalRecentering.holds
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

variable {c : Parameters} {σ : ℝ} (s : Installation v i r c.privateDim N X (σ / 4) ξ)
    {Y K : Type} [Fintype Y] [Field K] [NumberField K] {o : ℕ}

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N')
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)

variable (p : ℕ) [Fact p.Prime] (hσ : 0 < σ)

local notation "grid₀" => gridSource s perm hn he p hσ
local notation "δ₀" => gridMargin k (σ / 4) (σ / 2) 0 r
local notation "run₀" => PassiveWindows.programs (MarkedSource.a grid₀) perm
local notation "hδ₀" => And.left (gridMargin_half hσ a.c.large 0 r)

local instance sampleSound : Presentation.Sound := Presentation.Sound.holds
attribute [local instance] Reverse.Arch.nonzero

private theorem day_tendsto (j : Fin s.group.m) :
    Tendsto (fun l => s.day l j) U (s.group.v j).F.W.U := by
  change Tendsto τ U a.c.pod.b.U
  rw [a.filter]
  exact le_rfl

variable {ρ : Type} {M₀ y : ℝ} {E : Envelope}
    (b : ChartRoute v i Y K (c.ordinary + c.privateDim))
    (hy : |y| ≤ M₀) (D : Bool → ℕ → Signed.Block N')

set_option maxHeartbeats 400000 in
/-- Both source inputs to the aligned trial comparisons. The
observations come from `scheduled_windows` at each raw position.
Only the equality to the actual signed blocks is needed at that index. -/
theorem grid_samples
    (reads : ∀ᶠ l in U, ∃ (x : PriceRows.Arch c (τ l) ρ)
      (u : s.Terminal Y K l) (last : GrowthBudget K b.p)
      (paid : (s.chartBanks b l u perm last).Fits a.c.large (τ l) r
        (M₀ + δ₀ / (units a.c.large (τ l) r).R) E) (C₁ C₂ : ℝ),
      (∀ dir f, let rows := gridRows (c := c) (paid.price false) p hδ₀ C₁ C₂ hy dir
        (D dir l).source.minus f = (rows.source c false).values x f ∧
        (D dir l).source.plus f = (rows.source c true).values x f) ∧
      ∀ f, s.chart_observations perm hn he l x b u last paid p hδ₀ C₁ C₂ hy f) :
    WindowPrice.Samples U (fun f => (run₀ f).forward)
        (PeriodBounds.signal k r * y) (fun l => (D true l).source) ∧
    WindowPrice.Samples U (fun f => (run₀ f).backward)
        (PeriodBounds.signal k r * y) (fun l => (D false l).source) := by
  constructor
  · refine ArchOutput.Samples.forward (b := D true) (grid₀).a perm
      (fun j l => s.day l j) s.day_tendsto (s.gridSource_transfer perm hn he p hσ) ?_ ?_
    · intro f
      filter_upwards [reads] with l ⟨x, u, last, h, A, B, eq, obs⟩
      rw [(eq true f).1]
      exact (obs f).1.1
    · intro f
      filter_upwards [reads] with l ⟨x, u, last, h, A, B, eq, obs⟩
      rw [(eq true f).2]
      exact (obs f).1.2
  · refine ArchOutput.Samples.backward (b := D false) (grid₀).a perm
      (fun j l => s.day l j) s.day_tendsto (s.gridSource_transfer perm hn he p hσ) ?_ ?_
    · intro f
      filter_upwards [reads] with l ⟨x, u, last, h, A, B, eq, obs⟩
      rw [(eq false f).1]
      exact (obs f).2.1
    · intro f
      filter_upwards [reads] with l ⟨x, u, last, h, A, B, eq, obs⟩
      rw [(eq false f).2]
      exact (obs f).2.2

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

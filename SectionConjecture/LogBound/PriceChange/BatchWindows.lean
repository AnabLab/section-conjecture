import SectionConjecture.LogBound.PriceChange.ChartObs
import SectionConjecture.LogBound.PriceChange.PanelReadings

/-!
# The signed observations at the price of the installed test

Trmean 190–222 and Proof-PrescribedRows §§3–4. The signed physical
comparisons use one marking, one window and the same grid.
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

local instance signedSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance signedRecentering : GlobalRecentering := GlobalRecentering.holds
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

local notation "lift₀" => (fun j => Prod.fst (Plant.Readings.entry Γ m i j))

variable {ρ : Type} (l : ℕ) (x : PriceRows.Arch c (τ l) ρ)
    {M₀ δ y : ℝ} {E : Envelope}
    (b : ChartRoute v i Y K (c.ordinary + c.privateDim)) (u : s.Terminal Y K l)
    (last : GrowthBudget K b.p)
    (paid : (s.chartBanks b l u perm last).Fits a.c.large (τ l) r
      (M₀ + δ / (units a.c.large (τ l) r).R) E)
    (p₀ : ℕ) [Fact p₀.Prime] (hδ : 0 < δ) (C₁ C₂ : ℝ) (hy : |y| ≤ M₀)
    (f : Fin N')

local notation "F₀" => gridRows (c := c) (paid.price false) p₀ hδ C₁ C₂ hy true
local notation "port₀" => issuedPort (F₀) x

set_option maxHeartbeats 400000 in
/-- A physical reading at the arithmetic label of an installed
source. Only the palette, phase data and terminal action are needed at
the particular sample. -/
theorem at_chart (reads : s.ChartReadsAt b l)
    (hp : T l = (palette (F₀) x).1.2)
    (hx : x.2 = s.z) (hslot : s.AtChartSlots b x.1.1.2 x.1.2.1)
    (hu : ∀ j, AbsoluteGate (port₀).σ (port₀).z (u j))
    (hg : ∀ j, (s.gate j).mat (τ l) = (port₀).evalM (u j).val) :
    Panel.Readings (g := s.group) (endpoint := s.endpoint)
      (l := r) (n := N') (ε := ξ) (fit := scaled_pair_fits s.p.fit s.positive)
      (F := .leaf s.pick) (q := s.p.q) (hc := s.p.hc) (hz := s.p.hz) (K := s.p.K)
      (hs := s.hs) (z := s.z) (P₀ := c) (ρ := ρ) (b := τ l) (M := M₀) (δ := δ)
      (y := y) (E := E) (hk := a.c.large) (J := Y) (L := K) (depth := b.p)
      X (lift₀) s.panel perm (s.day l) x b.φ b.S (s.chartPrice b l last)
      b.slot b.wind b.shift (s.chartBlocks b l u) paid p₀ hδ C₁ C₂ hy := by
  intro j
  have ports := s.chart_grid_ports b perm l x u last paid p₀ hδ C₁ C₂ hy true hx hslot j
  exact ⟨s.gate j, s.panel_last j, a.bell_palette l (F₀) x hp,
    reads u j (port₀) x.1.1.2 ports (hu j) (hg j)⟩

set_option maxHeartbeats 400000 in
/-- The four signed windows at the arithmetic label of an installed
source. Only the palette, phase data and terminal action are needed at
the particular sample. -/
theorem chart_windows (reads : s.ChartReadsAt b l)
    (hp : T l = (palette (F₀) x).1.2)
    (hx : x.2 = s.z) (hslot : s.AtChartSlots b x.1.1.2 x.1.2.1)
    (hu : ∀ j, AbsoluteGate (port₀).σ (port₀).z (u j))
    (hg : ∀ j, (s.gate j).mat (τ l) = (port₀).evalM (u j).val) :
    s.chart_observations perm hn he l x b u last paid p₀ hδ C₁ C₂ hy f := by
  unfold chart_observations
  exact Panel.Readings.observations (g := s.group) (endpoint := s.endpoint)
      (l := r) (n := N') (β := β) (ε := ξ) (fit := scaled_pair_fits s.p.fit s.positive)
      (F := .leaf s.pick) (q := s.p.q) (hc := s.p.hc) (hz := s.p.hz) (K := s.p.K)
      (hs := s.hs) (z := s.z) (P₀ := c) (ρ := ρ) (b := τ l) (M := M₀) (δ := δ)
      (y := y) (E := E) (hk := a.c.large) (J := Y) (L := K) (depth := b.p)
      X (lift₀) s.panel perm hn s.hξ s.p.close he (s.day l) x b.φ b.S (s.chartPrice b l last)
      b.slot b.wind b.shift (s.chartBlocks b l u) paid p₀ hδ C₁ C₂ hy f
      (s.at_chart perm l x b u last paid p₀ hδ C₁ C₂ hy reads hp hx hslot hu hg)

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

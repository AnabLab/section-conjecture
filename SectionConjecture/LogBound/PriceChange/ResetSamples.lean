import SectionConjecture.LogBound.PriceChange.ResetFits
import SectionConjecture.LogBound.PriceChange.ResetWindows
import SectionConjecture.LogBound.PriceChange.ResetInvoice
import SectionConjecture.LogBound.PriceChange.ScheduledBanks
import SectionConjecture.LogBound.PriceChange.TerminalSamples

/-!
# Signed samples from the scheduled reset banks

Trmean 190–222 and trchoice 371–425. The nominated digits determine
the rounded source and the last moving change. The scalar schedule
is read at the original port for both orders of the same marked pair.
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

local instance resetSamplesSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance resetSamplesRecentering : GlobalRecentering := GlobalRecentering.holds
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

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {σ : ℝ} {c : Parameters} (s : Installation v i r c.privateDim N X (σ / 4) ξ)
    (input : ∀ j, s.ResetDigits j)
    {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N')
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)
    (p : ℕ) [Fact p.Prime] (hσ : 0 < σ)
    {Y K : Type} [Fintype Y] [Field K] [NumberField K]
    (b : ChartRoute v i Y K (c.ordinary + c.privateDim))
    {ρ : Type} {M₀ y : ℝ} {E : Envelope} (hy : |y| ≤ M₀) (D : Bool → ℕ → Signed.Block N')

local notation "lift₀" => (fun j => Prod.fst (Plant.Readings.entry Γ m i j))
local notation "δ₀" => gridMargin k (σ / 4) (σ / 2) 0 r
local notation "hδ₀" => And.left (gridMargin_half hσ a.c.large 0 r)
local notation "grid₀" => resetGridSource s input perm hn he p hσ
local notation "run₀" => PassiveWindows.programs (MarkedSource.a grid₀) perm

set_option maxHeartbeats 400000 in
/-- For one bounded strike, it suffices to read the scheduled steps
and identify the two signed values with those of the actual grid. -/
theorem reset_samples {R₀ : ℝ}
    (hl : (s.design.pair.letters : ℝ) + 2 ≤ E.F) (ht : s.p.T ≤ E.F)
    (hm : s.design.pair.scoreBound + (M₀ + σ / 4) ≤ E.F)
    (hD : 8 * s.dimension + 2 ≤ E.F)
    (allow : 10 * gateAllowance s.m₀ + 5 * gateAllowance s.m₁ + R₀ ≤ E.F)
    (issued : ∀ᶠ l in U,
      ∃ (x : PriceRows.Arch c (τ l) ρ) (steps : ∀ j, s.Scheduled l j K b.p)
        (last : GrowthBudget K b.p) (C₁ C₂ : ℝ),
        T l = RowLaws.decode (PeriodBounds.ExactCosts.Warm none (VolumeComparison.tick (τ l))) x.1.2.2 ∧
        x.2 = s.z ∧ s.AtChartSlots b x.1.1.2 x.1.2.1 ∧
        (∀ j, (steps j).Reads (b.port x.1.2.1 s.z x.1.1.2)) ∧
        VolumeComparison.tick (τ l) * (5 * last.pit b.S) ≤ PeriodBounds.signal k r * R₀ ∧
        (∀ j, last.Carries (s.scheduledUnits steps j)) ∧
        ∀ paid : (s.resetBanks input b l (s.scheduledUnits steps) perm last).Fits
            a.c.large (τ l) r (M₀ + δ₀ / (units a.c.large (τ l) r).R) E,
          ∀ dir f, let rows := gridRows (c := c) (paid.price false) p hδ₀ C₁ C₂ hy dir
            (D dir l).source.minus f = (rows.source c false).values x f ∧
            (D dir l).source.plus f = (rows.source c true).values x f) :
    WindowPrice.Samples U (fun f => (run₀ f).forward)
        (PeriodBounds.signal k r * y) (fun l => (D true l).source) ∧
    WindowPrice.Samples U (fun f => (run₀ f).backward)
        (PeriodBounds.signal k r * y) (fun l => (D false l).source) := by
  have tends (j : Fin s.group.m) : Tendsto (fun l => s.day l j) U (s.group.v j).F.W.U := by
    change Tendsto τ U a.c.pod.b.U
    rw [a.filter]
    exact le_rfl
  have fixed : ∀ j x z, (s.φ j).u.shift x (s.φ j).j = (s.φ j).u.shift z (s.φ j).j := by
    obtain ⟨_, _, _, _, _, _, _, _, slots, _⟩ := issued.exists
    exact slots.fixed
  have room : s.design.pair.scoreBound + (M₀ + δ₀ / PeriodBounds.signal k r) ≤ E.F := by
    have h : δ₀ / PeriodBounds.signal k r = σ / 4 := (gridMargin_half hσ a.c.large 0 r).2.2
    rw [h]
    exact hm
  refine Panel.terminal_samples (g := s.group) (endpoint := s.endpoint) (hs := s.hs)
    (l := r) (n := N') (β := σ / 4) (ε := ξ) (fit := scaled_pair_fits s.p.fit s.positive)
    (F := .leaf s.pick) (q := s.p.q) (hc := s.p.hc) (hz := s.p.hz) (K := s.p.K) (z := s.z)
    (P₀ := c) (ρ := ρ) (M := M₀) (δ := δ₀) (y := y) (E := E)
    (hk := a.c.large) (J := Y) (L := K) (depth := b.p)
    X lift₀ (s.resetPanel input) perm hn s.hξ s.p.close he
    b.φ b.S b.slot b.wind b.shift p hδ₀ hy τ (fun j l => s.day l j) tends D ?_
  filter_upwards [s.reset_paid_readings input b perm (M₀ := M₀) (δ := δ₀)
    hn hl ht room hD allow fixed, issued] with l h run
  obtain ⟨x, steps, last, C₁, C₂, thermal, hx, slots, hsteps, pit, carries, rows⟩ := run
  have paid := h.2 (s.scheduledUnits steps) last pit carries
  refine ⟨x, s.chartPrice b l last,
    (fun f => s.resetBlocks input b l (s.scheduledUnits steps) (labels s.group perm f).1),
    paid, C₁, C₂, rows paid, fun f => ?_⟩
  let F₀ := gridRows (c := c) (paid.price false) p hδ₀ C₁ C₂ hy true
  have eq : issuedPort F₀ x = b.port x.1.2.1 x.2 x.1.1.2 := rfl
  rw [hx] at eq
  refine s.reset_windows input perm hn he l x b (s.scheduledUnits steps) last paid
    p hδ₀ C₁ C₂ hy f h.1 thermal hx slots ?_ ?_
  · rw [eq]
    exact fun j => (s.scheduled_at steps j (hsteps j)).2.1
  · rw [eq]
    exact fun j => (s.scheduled_at steps j (hsteps j)).2.2

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

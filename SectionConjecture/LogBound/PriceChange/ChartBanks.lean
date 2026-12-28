import SectionConjecture.LogBound.PriceChange.PanelPayment
import SectionConjecture.LogBound.PriceChange.ChartRoute
import SectionConjecture.LogBound.PriceChange.ChartUnits

/-!
# The price of banks using a shared chart

Trchoice 6–23 and trmean 190–222. The same retained day supplies
the payment of the actual rows over the shared coordinate system,
for any terminal actions within the remaining allowance.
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

local instance chartBanksSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance chartBanksRecentering : GlobalRecentering := GlobalRecentering.holds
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

variable (s : Installation v i r n N X β ξ)
    {Y K : Type} [Fintype Y] [Field K] [NumberField K] {o : ℕ}

variable (d₁ : ChartRoute v i Y K o)
variable (l : ℕ) (u : s.Terminal Y K l)

set_option maxHeartbeats 400000 in
/-- Use the actual moving gates, scalar gates and terminal action
at the marking, before selecting a window. -/
def chartBlocks (j : Fin (count Γ m i)) :
    Columns.Charts.Units (s.panel j).charts s.hs (s.day l j) Y K :=
  (v.pairAt i j).chartUnits s.ha s.inner s.cal s.hb (s.φ j) (s.D j)
    (s.hm j) (s.hm' j) (s.panel j).charts s.hs (s.day l j) (d₁.q j) (d₁.χ j) d₁.φ (u j)

set_option maxHeartbeats 400000 in
/-- The same budget pays the row at every physical window. -/
theorem chartBlocks_paid (last : GrowthBudget K d₁.p) (carry : ∀ j, last.Carries (u j))
    (j : Fin (count Γ m i)) (pp : Fin s.group.P) :
    ((s.chartBlocks d₁ l u j).row pp).Paid (s.chartPrice d₁ l last) := by
  refine (v.pairAt i j).chartUnits_paid s.ha s.inner s.cal s.hb (s.φ j) (s.D j)
    (s.hm j) (s.hm' j) (s.panel j).charts s.hs (s.day l j) (d₁.q j) (d₁.χ j) d₁.φ (u j)
    (d₁.he j) (d₁.he' j) (d₁.covers j).1 (d₁.cover.inputs j) (d₁.covers j).2 ?_ ?_ pp
  · exact GroupBudget.merge_le
      (fun j => ((v.pairAt i j).chartBudget (d₁.q j) d₁.φ s.b.n (τ l)).rename
        (Function.Embedding.refl _) d₁.p)
      (fun j => ((v.pairAt i j).scalarBudget d₁.φ s.b.n (τ l)).rename (d₁.χ j) d₁.p) last j
  · exact (carry j).up (GroupBudget.last_le _ _ last)

variable {N' : ℕ} (perm : Fin N' ≃ Fin N) (last : GrowthBudget K d₁.p)

set_option maxHeartbeats 400000 in
/-- The bank at each position belongs to exactly the marking
and window of the source in the specified arithmetic order. -/
def chartBanks : Banks s.design N' o :=
  physicalBanks (g := s.group) (p := fun j => (s.panel j).f)
    (j := fun j => (s.panel j).j) (fun j => (s.panel j).charts) s.hs
    perm (fun _ => τ l) d₁.φ d₁.S (s.chartPrice d₁ l last) d₁.slot d₁.wind d₁.shift
    (fun a => s.chartBlocks d₁ l u (labels s.group perm a).1)

set_option maxHeartbeats 400000 in
/-- On one event the actual arithmetic banks meet all requirements
before choosing an order of the two terms. The terminal contributions
can be selected after selecting the day. -/
theorem chart_fits {B₀ : Envelope} {R₀ M₀ : ℝ} (hn : 0 < N')
    (hl : ((s.p.design s.pick).pair.letters : ℝ) + 2 ≤ B₀.F) (ht : s.p.T ≤ B₀.F)
    (hm : (s.p.design s.pick).pair.scoreBound + M₀ ≤ B₀.F)
    (hD : 8 * s.dimension + 2 ≤ B₀.F)
    (allow : 10 * gateAllowance s.m₀ + 5 * gateAllowance s.m₁ + R₀ ≤ B₀.F) :
    ∀ᶠ l in U, ∀ (u : s.Terminal Y K l) (last : GrowthBudget K d₁.p),
      VolumeComparison.tick (τ l) * (5 * last.pit d₁.S) ≤ PeriodBounds.signal k r * R₀ →
      (∀ j, last.Carries (u j)) →
      (s.chartBanks d₁ l u perm last).Fits a.c.large (τ l) r M₀ B₀ := by
  have pit := s.chart_pit d₁ allow
  filter_upwards [pit, s.bank_bounds hl ht] with l hp hb
  intro u last hent hu
  rw [← s.design_eq] at hl hm
  exact paid_physical (g := s.group) (p := fun j => (s.panel j).f)
    (j := fun j => (s.panel j).j) (fun j => (s.panel j).charts) s.hs perm (s.day l)
    d₁.φ d₁.S (s.chartPrice d₁ l last) d₁.slot d₁.wind d₁.shift
    (fun a => s.chartBlocks d₁ l u (labels s.group perm a).1)
    a.c.large hn d₁.depth (hp last hent) hl hm hD hb
    (fun a => s.chartBlocks_paid d₁ l u last hu _ (labels s.group perm a).2)

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

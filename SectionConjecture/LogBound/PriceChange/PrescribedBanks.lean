import SectionConjecture.LogBound.PriceChange.ArithmeticBlocks
import SectionConjecture.LogBound.PriceChange.ArithmeticBanks
import SectionConjecture.LogBound.PriceChange.CutbackBanks

/-!
# Recovering the prescribed banks on a marked sample

Proof-PrescribedRows §§1–4 and 8. The physical label of each
window is exactly its label in the given enumeration. The budget
can therefore be chosen with the programs, independently of any
calibration used for the estimates.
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

local instance prescribedBanksSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance prescribedBanksRecentering : GlobalRecentering := GlobalRecentering.holds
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

variable {N' : ℕ} (perm : Fin N' ≃ Fin N) (last : GrowthBudget K d₁.p)

local notation "pairs" => MarkedArray.pairAt v i
local notation "moving₀" => (fun j => Paired.moving (pairs j))
local notation "scalar₀" => (fun j => Paired.scalar (pairs j))


set_option maxHeartbeats 400000 in
/-- Evaluate the arithmetic construction on the assigned entries
at the replica and day of this array. -/
def prescribedBanks : Banks s.design N' o :=
  letI : ∀ b, NeZero ((a.priceBoard s.cal r).board.m b) := (a.priceBoard s.cal r).board.wide
  arithmeticBanks η moving₀ scalar₀ s.b.n s.H.toReg (a.priceBoard s.cal r).board.P (a.priceBoard s.cal r).board.m s.hm s.hm'
    (scaled_pair_fits s.p.fit s.positive) (.leaf s.pick) s.p.q s.p.hc s.p.K s.p.hz
    (fun j => (s.inputs j).digits) (fun j => (s.panel j).charts.warm.dyadic)
    (τ l) d₁.q d₁.χ d₁.φ u d₁.S last d₁.slot d₁.wind d₁.shift (perm.trans s.order)

set_option maxHeartbeats 400000 in
/-- No reordering or change in the number of copies is needed. -/
theorem cutbackBanks_eq :
    s.cutbackBanks d₁ l u perm last = s.prescribedBanks d₁ l u perm last := by
  exact FixedPorts.physical_eq (g := s.group) (p := fun j => (s.panel j).f)
    (j := fun j => (s.panel j).j) (fun j => (s.panel j).charts) s.hs perm (s.day l)
    d₁.φ d₁.S (s.cutbackPrice d₁ l last) d₁.slot d₁.wind d₁.shift
    (fun a => s.chartBlocks d₁ l u (labels s.group perm a).1)
    (fun a => s.rawRow d₁ l u (s.order (perm a)).1 (s.order (perm a)).2)
    (fun a => s.chart_row d₁ l u (s.order (perm a)).1 (s.order (perm a)).2)

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

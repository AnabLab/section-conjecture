import SectionConjecture.LogBound.PriceChange.ArithmeticWindow
import SectionConjecture.LogBound.PriceChange.ChartBanks
import SectionConjecture.LogBound.PriceChange.FixedBanks

/-!
# Comparing arithmetic rows with installed rows

Trwindow 209–221 and Proof-PrescribedRows §§1–4. Evaluate the two
programs at the given replica and day. The two window labels are
kept in the order specified by the plan.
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

local instance arithmeticBlocksSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance arithmeticBlocksRecentering : GlobalRecentering := GlobalRecentering.holds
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

variable (j : Fin (count Γ m i)) (pp : Fin s.group.P)

local notation "pair₀" => MarkedArray.pairAt v i j

set_option maxHeartbeats 400000 in
/-- The unsampled formula applied to the data of one marking. -/
def rawRow : FixedPorts.Packed s.design Y K :=
  letI : ∀ b, NeZero ((a.priceBoard s.cal r).board.m b) := (a.priceBoard s.cal r).board.wide
  arithmeticRow (pair₀).moving η (pair₀).scalar s.b.n s.H.toReg s.group.P
    (a.priceBoard s.cal r).board.m (s.hm j) (s.hm' j) (scaled_pair_fits s.p.fit s.positive)
    (.leaf s.pick) s.p.q s.p.hc s.p.K s.p.hz (s.inputs j).digits
    (s.panel j).charts.warm.dyadic (τ l) pp (VolumeComparison.tick (τ l))
    (d₁.q j) (d₁.χ j) d₁.φ (u j)

set_option maxHeartbeats 400000 in
/-- The arithmetic formula computes the whole dependent row,
including the bank and its port layout. -/
theorem chart_row :
    FixedPorts.pack ((s.chartBlocks d₁ l u j).row pp) = s.rawRow d₁ l u j pp := by
  have he : (s.group.v j).F.W.eps (s.day l j) = VolumeComparison.tick (τ l) :=
    congrFun (s.d₀.step.symm.trans a.c.step) (τ l)
  exact (s.panel j).charts.fixed_pair s.hs (s.day l j)
    ((d₁.q j).axis true) ((d₁.q j).axis false) (RingHom.id qbar) (pair₀).scalar.φ
    (Function.Embedding.refl _) (d₁.χ j) d₁.φ
    ((pair₀).moving.chartUnits η (d₁.q j) s.b.n (τ l) (s.hm j))
    ((pair₀).scalar.chartUnits s.b.n (τ l) (s.hm' j)) (u j) he pp

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

import SectionConjecture.LogBound.PriceChange.ResetPair
import SectionConjecture.LogBound.PriceChange.ResetEquality
import SectionConjecture.LogBound.PriceChange.ResetBlocks
import SectionConjecture.LogBound.PriceChange.PrescribedBanks

/-!
# Arithmetic banks on the nominated layout

Trmean 23–35 and 190–222. Use the digit layout of each nominated
marking and its own change of output. The order, price, initial
motion, and all scalar actions come from the same arithmetic sample.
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

local instance resetArithmeticSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance resetArithmeticRecentering : GlobalRecentering := GlobalRecentering.holds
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

variable (input : ∀ j, s.ResetDigits j)
variable (d₁ : ChartRoute v i Y K o)
variable (l : ℕ) (u : s.Terminal Y K l)

variable (j : Fin (count Γ m i)) (pp : Fin s.group.P)

local notation "pair₀" => MarkedArray.pairAt v i j

set_option maxHeartbeats 400000 in
/-- The unsampled formula applied to the data of one marking. -/
def rawResetRow : FixedPorts.Packed s.design Y K :=
  letI : ∀ b, NeZero ((a.priceBoard s.cal r).board.m b) := (a.priceBoard s.cal r).board.wide
  arithmeticResetRow (pair₀).moving η (pair₀).scalar s.b.n s.H.toReg s.group.P
    (a.priceBoard s.cal r).board.m (s.hm j) (s.hm' j) (scaled_pair_fits s.p.fit s.positive)
    (.leaf s.pick) s.p.q s.p.hc s.p.K s.p.hz (input j).digits
    (s.resetPanel input j).charts.warm.dyadic (τ l) pp (VolumeComparison.tick (τ l))
    (d₁.q j) (d₁.χ j) d₁.φ (u j) (s.resetChange input j (τ l))

set_option maxHeartbeats 400000 in
/-- The arithmetic formula computes the whole dependent row,
including the bank and its port layout. -/
theorem reset_chart_row :
    FixedPorts.pack ((s.resetBlocks input d₁ l u j).row pp) = s.rawResetRow input d₁ l u j pp := by
  have he : (s.group.v j).F.W.eps (s.day l j) = VolumeComparison.tick (τ l) :=
    congrFun (s.d₀.step.symm.trans a.c.step) (τ l)
  exact (s.resetPanel input j).charts.fixed_reset_pair s.hs (s.day l j)
    ((d₁.q j).axis true) ((d₁.q j).axis false) (RingHom.id qbar) (pair₀).scalar.φ
    (Function.Embedding.refl _) (d₁.χ j) d₁.φ
    ((pair₀).moving.chartUnits η (d₁.q j) s.b.n (τ l) (s.hm j))
    ((pair₀).scalar.chartUnits s.b.n (τ l) (s.hm' j)) (u j) (s.resetChange input j) he pp

variable {N' : ℕ} (perm : Fin N' ≃ Fin N) (last : GrowthBudget K d₁.p)

local notation "pairs" => MarkedArray.pairAt v i
local notation "moving₀" => (fun j => Paired.moving (pairs j))
local notation "scalar₀" => (fun j => Paired.scalar (pairs j))

set_option maxHeartbeats 400000 in
/-- Evaluate the arithmetic construction on the nominated layout
at the replica and day of this array. -/
def nominatedResetBanks : Banks s.design N' o :=
  letI : ∀ b, NeZero ((a.priceBoard s.cal r).board.m b) := (a.priceBoard s.cal r).board.wide
  arithmeticResetBanks η moving₀ scalar₀ s.b.n s.H.toReg (a.priceBoard s.cal r).board.P
    (a.priceBoard s.cal r).board.m s.hm s.hm'
    (scaled_pair_fits s.p.fit s.positive) (.leaf s.pick) s.p.q s.p.hc s.p.K s.p.hz
    (fun j => (input j).digits) (fun j => (s.resetPanel input j).charts.warm.dyadic)
    (τ l) d₁.q d₁.χ d₁.φ u d₁.S last d₁.slot d₁.wind d₁.shift (perm.trans s.order)
    (fun j => (input j).ρ)

set_option maxHeartbeats 400000 in
/-- The price is the preassigned scalar cutback. The comparison includes
the bank, all port numberings and both terminal actions in the issued order. -/
theorem reprice_resetBanks :
    (s.resetBanks input d₁ l u perm last).reprice (s.cutbackPrice d₁ l last) =
      s.nominatedResetBanks input d₁ l u perm last := by
  let : ∀ b, NeZero ((a.priceBoard s.cal r).board.m b) := (a.priceBoard s.cal r).board.wide
  refine Eq.trans ?_ (arithmeticResetBanks_assemble η moving₀ scalar₀ s.b.n s.H.toReg
    (a.priceBoard s.cal r).board.P (a.priceBoard s.cal r).board.m s.hm s.hm'
    (scaled_pair_fits s.p.fit s.positive) (.leaf s.pick) s.p.q s.p.hc s.p.K s.p.hz
    (fun j => (input j).digits) (fun j => (s.resetPanel input j).charts.warm.dyadic)
    (τ l) d₁.q d₁.χ d₁.φ u d₁.S last d₁.slot d₁.wind d₁.shift (perm.trans s.order)
    (fun j => (input j).ρ)).symm
  exact FixedPorts.physical_eq (g := s.group) (p := fun j => (s.resetPanel input j).f)
    (j := fun j => (s.resetPanel input j).j) (fun j => (s.resetPanel input j).charts)
    s.hs perm (s.day l) d₁.φ d₁.S (s.cutbackPrice d₁ l last) d₁.slot d₁.wind d₁.shift
    (fun a => s.resetBlocks input d₁ l u (labels s.group perm a).1)
    (fun a => s.rawResetRow input d₁ l u (s.order (perm a)).1 (s.order (perm a)).2)
    (fun a => s.reset_chart_row input d₁ l u (s.order (perm a)).1 (s.order (perm a)).2)

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

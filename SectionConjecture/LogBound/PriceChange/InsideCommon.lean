import SectionConjecture.LogBound.PriceChange.InsidePrice
import SectionConjecture.LogBound.PriceChange.PointSlope
import SectionConjecture.LogBound.PriceChange.SeedSlopes

/-!
# Common charges on the internal H bank

Trchoice 34–72 and trmean 190–202. Use one local majorant for
the moving gates on a chosen variable. The scalar bound is needed
only at the scalar cusp. Both charges hold uniformly in the day.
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

local instance insidePriceSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance insidePriceRecentering : GlobalRecentering := GlobalRecentering.holds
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

open OperandCosts
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable (l : ℕ) (u : s.Terminal Y K l) {N' : ℕ} (perm : Fin N' ≃ Fin N)
    (last : GrowthBudget K d₁.p) (S : Y → ℝ)

open HodgeBounds.CompositeHeights (Airy)

namespace ChartRoute

/-- Data on a variable before choosing the sample and the replica.
Every wire using it is compared over the algebraic numbers. -/
structure AxisPaid (y : Y) (g V W D : ℝ) : Prop where
  point : ∃ A : Airy qbar, (∀ j, (v.pairAt i j).OnVariable (d₁.q j) y A) ∧
    AxisCharge g V W (Emb.mean qbar A.val) D
  seed : y = d₁.y → ∃ A : Airy qbar, (∀ j ξ, (v.pairAt i j).scalar.P.w.s ξ ≤ A ξ) ∧
    AxisCharge g V W (Emb.mean qbar A.val) D

variable {d₁} {g V W D : ℝ} {y : Y}

omit [Fintype Y] [Nonempty Γ] in
theorem AxisPaid.charges (h : d₁.AxisPaid y g V W D) (b l : ℕ) :
    AxisCharge g V W ((d₁.pointBudget b l).slope y) D ∧
    AxisCharge g V W ((d₁.seedBudget b l).slope y) D := by
  obtain ⟨A, ha, cost⟩ := h.point
  have hp := cost.of_le (d₁.pointBudget_slope b l y A ha)
  refine ⟨hp, ?_⟩
  by_cases hy : y = d₁.y
  · obtain ⟨B, hb, cost'⟩ := h.seed hy
    rw [hy]
    exact cost'.of_le (d₁.seedBudget_slope_of_airy b l B hb)
  · rw [d₁.seedBudget_slope_zero b l hy]
    exact hp.of_le ((d₁.pointBudget b l).slope_nonneg y)

end ChartRoute

variable {F H g C₀ t : ℝ} {m₀ : ℕ}

set_option maxHeartbeats 400000 in
/-- Use the same two offsets as on the main bank. The fixed part
of the last action can be added to the second bound here as well. -/
theorem inside_common (c : Cutoffs k (Flags.Amplitude.dyadic m₀) (τ l) r)
    (hF : (Fintype.card Y : ℝ) ≤ F) (hg : 0 < g) (hH : 0 < H) (hc : 0 ≤ C₀)
    (pay : ∀ y, d₁.AxisPaid y g H (k ^ t) (S y)) :
    Common (s.inside d₁ l u perm last S).banks F H t g
      (v.pointOffset i) (v.seedOffset i + C₀) c := by
  refine Charges.internal_common (d₁.pointBudget s.b.n l) (d₁.seedBudget s.b.n l)
    hF (s.chartPrice_zero d₁ l) (d₁.pointBudget_offset _ _).le ?_ a.c.large hg hH ?_
  · exact (d₁.seedBudget_offset _ _).le.trans (le_add_of_nonneg_right hc)
  · exact fun y => (pay y).charges s.b.n l

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

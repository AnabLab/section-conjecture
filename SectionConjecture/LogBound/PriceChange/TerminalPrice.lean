import SectionConjecture.LogBound.PriceChange.ChartEval
import SectionConjecture.LogBound.PriceChange.RampBudget

/-!
# Terminal charges at the retained observations

Trchoice 61–88 and trmean 190–222. Price and evaluate the actual
physical banks before the choice of a grid point or order.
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

local instance paidSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance paidRecentering : GlobalRecentering := GlobalRecentering.holds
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

variable (b : ChartRoute v i Y K o) {N' : ℕ} (perm : Fin N' ≃ Fin N)

open ArchOutput

/-- A common event for row payment and the evaluation of every
terminal gate, with the actual tolerance of the rounded grid. -/
theorem paid_readings {E : Envelope} {R₀ M₀ δ : ℝ} (hn : 0 < N')
    (hl : (s.design.pair.letters : ℝ) + 2 ≤ E.F) (ht : s.p.T ≤ E.F)
    (hm : s.design.pair.scoreBound + (M₀ + δ / PeriodBounds.signal k r) ≤ E.F)
    (hD : 8 * s.dimension + 2 ≤ E.F)
    (allow : 10 * gateAllowance s.m₀ + 5 * gateAllowance s.m₁ + R₀ ≤ E.F)
    (fixed : ∀ j x y, (s.φ j).u.shift x (s.φ j).j = (s.φ j).u.shift y (s.φ j).j) :
    ∀ᶠ l in U, s.ChartReadsAt b l ∧
      ∀ (u : s.Terminal Y K l) (last : GrowthBudget K b.p),
        VolumeComparison.tick (τ l) * (5 * last.pit b.S) ≤ PeriodBounds.signal k r * R₀ →
        (∀ j, last.Carries (u j)) →
        (s.chartBanks b l u perm last).Fits a.c.large (τ l) r
          (M₀ + δ / (units a.c.large (τ l) r).R) E := by
  rw [s.design_eq] at hl hm
  exact (s.chartBlocks_eval b fixed).and (s.chart_fits b perm hn hl ht hm hD allow)

set_option maxHeartbeats 400000 in
/-- The supremum of the terminal budgets only charges the two
ramp slots, independently of the number of markings. -/
theorem ramp_readings [DecidableEq Y] {E : Envelope} {M₀ δ : ℝ} (hn : 0 < N')
    (hl : (s.design.pair.letters : ℝ) + 2 ≤ E.F) (ht : s.p.T ≤ E.F)
    (hm : s.design.pair.scoreBound + (M₀ + δ / PeriodBounds.signal k r) ≤ E.F)
    (hD : 8 * s.dimension + 2 ≤ E.F)
    (x y : Y) (allow : 10 * gateAllowance s.m₀ + 5 * gateAllowance s.m₁ +
      60 * (b.S x + b.S y) / k ^ 9 ≤ E.F)
    (fixed : ∀ j x y, (s.φ j).u.shift x (s.φ j).j = (s.φ j).u.shift y (s.φ j).j) :
    ∀ᶠ l in U, s.ChartReadsAt b l ∧
      ∀ (u : s.Terminal Y K l) (w₀ : Fin (count Γ m i) → GrowthBudget K b.p),
        (∀ j, (w₀ j).Carries (u j)) →
        (∀ j, (w₀ j).m ≤ TerminalBudget.axes b.p x y
          (1 + 3 * Calendar.width s.orders r (τ l))) →
        (s.chartBanks b l u perm (Finset.univ.sup w₀)).Fits a.c.large (τ l) r
          (M₀ + δ / (units a.c.large (τ l) r).R) E := by
  have hf := s.paid_readings b perm (M₀ := M₀) (δ := δ) hn hl ht hm hD allow fixed
  have hstart : ∀ᶠ l in U, s.orders.start ≤ τ l := by
    have ht : ∀ᶠ t in a.c.pod.b.U, s.orders.start ≤ t :=
      a.c.free (eventually_ge_atTop _)
    rw [a.filter] at ht
    exact ThermalSamples.days.mp ht
  filter_upwards [hf, hstart] with l h hstart
  refine ⟨h.1, fun u w₀ hu hw => ?_⟩
  have hS : 0 ≤ b.S := fun j => (b.depth j).le
  obtain ⟨paid, pit⟩ := TerminalBudget.ramp_common
    (u := u) (Calendar.width s.orders r (τ l)) x y w₀ hw hu
  exact h.2 u _ (TerminalBudget.ramp_cap x y s.orders a.c.large hstart hS (pit b.S hS)) paid


end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
